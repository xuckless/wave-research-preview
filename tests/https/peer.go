// Go's crypto/tls and net/http on the other side of `main.wave`. `https.py` asks it.
//
//	peer serve CERT KEY VERSION             prints its port, and serves until it is ended
//	peer client PORT ROOTS NAME VERSION DO  says on one line what came of DO
//
// VERSION is 12 or 13. No session is kept between two runs.
package main

import (
	"bufio"
	"bytes"
	"context"
	"crypto/tls"
	"crypto/x509"
	"errors"
	"fmt"
	"io"
	"log"
	"maps"
	"net"
	"net/http"
	"net/http/httptrace"
	"os"
	"slices"
	"strings"
	"time"
)

var versions = map[string]uint16{"12": tls.VersionTLS12, "13": tls.VersionTLS13}

// What keeps a hang from lasting, and nothing else: no row depends on how fast the machine is.
const patience = 600 * time.Second

func must(err error) {
	if err != nil {
		fmt.Println("peer:", err)
		os.Exit(1)
	}
}

// What a handler sends by itself, without the server, and how it leaves.
func raw(w http.ResponseWriter, reply string, notify bool) {
	conn, _, err := w.(http.Hijacker).Hijack()
	must(err)
	secure := conn.(*tls.Conn)
	io.WriteString(secure, reply)
	if notify {
		secure.Close()
	} else {
		secure.NetConn().Close()
	}
}

var handlers = map[string]http.HandlerFunc{
	"/": func(w http.ResponseWriter, r *http.Request) { io.WriteString(w, "hello") },
	"/echo": func(w http.ResponseWriter, r *http.Request) {
		body, _ := io.ReadAll(r.Body)
		w.Write(body)
	},
	"/pieces": func(w http.ResponseWriter, r *http.Request) {
		for _, piece := range []string{"one ", "two ", "three"} {
			io.WriteString(w, piece)
			w.(http.Flusher).Flush()
		}
	},
	// A reply without a length ends where the connection does, and only `close_notify` says that this is all of it.
	"/whole": func(w http.ResponseWriter, r *http.Request) { raw(w, "HTTP/1.1 200 OK\r\n\r\nall of it", true) },
	"/cut":   func(w http.ResponseWriter, r *http.Request) { raw(w, "HTTP/1.1 200 OK\r\n\r\nall of", false) },
	"/short": func(w http.ResponseWriter, r *http.Request) {
		raw(w, "HTTP/1.1 200 OK\r\nContent-Length: 9\r\n\r\nall", true)
	},
	// Bytes that are no record, behind the handshake.
	"/junk": func(w http.ResponseWriter, r *http.Request) {
		conn, _, err := w.(http.Hijacker).Hijack()
		must(err)
		conn.(*tls.Conn).NetConn().Write([]byte("\x17\x03\x03\x00\x20" + strings.Repeat("j", 32)))
		// The other side reads all of it and leaves by itself.
		under := conn.(*tls.Conn).NetConn().(*net.TCPConn)
		under.CloseWrite()
		io.Copy(io.Discard, under)
		under.Close()
	},
}

func serve(chain, key, version string) {
	mux := http.NewServeMux()
	for path, handle := range handlers {
		mux.HandleFunc(path, handle)
	}
	l, err := net.Listen("tcp", "127.0.0.1:0")
	must(err)
	fmt.Println("port", l.Addr().(*net.TCPAddr).Port)
	server := &http.Server{Handler: mux, ErrorLog: log.New(io.Discard, "", 0), TLSNextProto: map[string]func(*http.Server, *tls.Conn, http.Handler){},
		TLSConfig: &tls.Config{MinVersion: versions[version], MaxVersion: versions[version]}}
	must(server.ServeTLS(l, chain, key))
}

type client struct {
	address string
	config  *tls.Config
}

func (c client) web() *http.Client {
	return &http.Client{Timeout: patience, Transport: &http.Transport{TLSClientConfig: c.config}}
}

// One request by net/http, with what it says about the connection.
func (c client) ask(web *http.Client, method, path string, body []byte) string {
	reused := false
	trace := &httptrace.ClientTrace{GotConn: func(i httptrace.GotConnInfo) { reused = i.Reused }}
	r, err := http.NewRequestWithContext(httptrace.WithClientTrace(context.Background(), trace), method, "https://"+c.address+path, bytes.NewReader(body))
	must(err)
	reply, err := web.Do(r)
	if err != nil {
		return "err " + why(err)
	}
	defer reply.Body.Close()
	got, err := io.ReadAll(reply.Body)
	if err != nil {
		return "err " + why(err)
	}
	said := string(got)
	if len(said) > 30 {
		said = fmt.Sprintf("%d bytes, same %t", len(got), bytes.Equal(got, body))
	}
	s := reply.TLS
	return fmt.Sprintf("%d %q %s %s reused=%t resumed=%t", reply.StatusCode, said, tls.VersionName(s.Version), s.NegotiatedProtocol, reused, s.DidResume)
}

func why(err error) string {
	var name x509.HostnameError
	var root x509.UnknownAuthorityError
	var cert x509.CertificateInvalidError
	switch {
	case errors.As(err, &name):
		return "another name"
	case errors.As(err, &root):
		return "unknown root"
	case errors.As(err, &cert) && cert.Reason == x509.Expired:
		// Go says `Expired` for one that is not valid yet as well.
		return "not valid now"
	}
	return err.Error()
}

// The first line of all that came until the end, and how the other side ended.
func end(conn io.Reader) (string, string) {
	all, err := io.ReadAll(bufio.NewReader(conn))
	how := "close_notify"
	if errors.Is(err, io.ErrUnexpectedEOF) {
		how = "cut"
	} else if err != nil {
		how = err.Error()
	}
	first, _, _ := strings.Cut(string(all), "\r\n")
	return first, how
}

func (c client) secure() *tls.Conn {
	conn, err := tls.Dial("tcp", c.address, c.config)
	must(err)
	conn.SetDeadline(time.Now().Add(patience))
	return conn
}

func (c client) plain() net.Conn {
	conn, err := net.Dial("tcp", c.address)
	must(err)
	conn.SetDeadline(time.Now().Add(patience))
	return conn
}

// The first bytes that a client would send.
func (c client) greeting() []byte {
	here, there := net.Pipe()
	go tls.Client(here, c.config).Handshake()
	b := make([]byte, 1<<16)
	n, err := there.Read(b)
	must(err)
	there.Close()
	return b[:n]
}

// Whether at least that many seconds went by since `start`. A wait is never too short on a busy machine, if `start` is taken
// before what makes the other side begin to wait. How long it may be is not asked: that the other side ends it shows in what
// comes then.
func waited(start time.Time, atLeast float64) string {
	s := time.Since(start).Seconds()
	if s >= atLeast {
		return "waited"
	}
	return fmt.Sprintf("after only %.1f s", s)
}

const request = "GET / HTTP/1.1\r\nHost: localhost\r\n\r\n"

// The time that the server of the rows about time gives for a head, and to a connection that rests, in seconds.
const head = 5.0

func (c client) still() string {
	got, _, _ := strings.Cut(c.ask(c.web(), "GET", "/", nil), " TLS")
	return got
}

func (c client) each(paths ...string) string {
	web := c.web()
	var all []string
	for _, path := range paths {
		got, _, _ := strings.Cut(c.ask(web, "GET", path, nil), " TLS")
		all = append(all, got)
	}
	return strings.Join(all, "; ")
}

var does = map[string]func(client) string{
	"get": func(c client) string { return c.ask(c.web(), "GET", "/", nil) },
	"post": func(c client) string {
		return c.ask(c.web(), "POST", "/echo", bytes.Repeat([]byte("0123456789"), 10_000))
	},
	// Two requests on one connection, and a third on a new one, which a server that resumes sessions would be offered.
	"twice": func(c client) string {
		web := c.web()
		first, second := c.ask(web, "GET", "/", nil), c.ask(web, "GET", "/", nil)
		web.CloseIdleConnections()
		return first + "; " + second + "; " + c.ask(web, "GET", "/", nil)
	},
	// Each gets 500, and the next request is answered on a new connection.
	"mistakes": func(c client) string { return c.each("/trap", "/memory", "/work", "/field", "/nothing", "/") },
	"large":    func(c client) string { return c.each("/large") },
	"many": func(c client) string {
		all := make(chan string)
		for range 64 {
			go func() { all <- c.still() }()
		}
		seen := map[string]int{}
		for range 64 {
			seen[<-all]++
		}
		return fmt.Sprint(seen)
	},
	"refused": func(c client) string {
		conn := c.secure()
		io.WriteString(conn, "GET / HTTP/1.1\r\n\r\n")
		first, how := end(conn)
		return first + "; " + how
	},
	// Half a request, and gone without a word.
	"cut": func(c client) string {
		conn := c.secure()
		io.WriteString(conn, request[:9])
		conn.NetConn().Close()
		return "cut; " + c.still()
	},
	"cut_reply": func(c client) string {
		conn := c.secure()
		io.WriteString(conn, "GET /large HTTP/1.1\r\nHost: localhost\r\n\r\n")
		conn.Read(make([]byte, 100))
		conn.NetConn().Close()
		return "cut; " + c.still()
	},
	// A record that nobody made: nothing comes back for as long as `tls` pauses, and the others are served meanwhile. It is
	// asked on several connections at once, since a pause of its own is drawn for each.
	"junk": func(c client) string {
		answers := make(chan string)
		const connections = 8
		for range connections {
			go func() {
				conn := c.secure()
				start := time.Now()
				conn.NetConn().Write([]byte("\x17\x03\x03\x00\x20" + strings.Repeat("j", 32)))
				other := c.still()
				_, how := end(conn)
				answers <- other + "; " + how + "; " + waited(start, 9)
			}()
		}
		all := map[string]bool{}
		for range connections {
			all[<-answers] = true
		}
		return strings.Join(slices.Sorted(maps.Keys(all)), " | ")
	},
	"no_tls": func(c client) string {
		conn := c.plain()
		io.WriteString(conn, request)
		all, _ := io.ReadAll(conn)
		return fmt.Sprintf("HTTP in the answer: %t; %s", bytes.Contains(all, []byte("HTTP")), c.still())
	},
	// Nothing at all has the time for a head.
	"silent": func(c client) string {
		start := time.Now()
		conn := c.plain()
		all, err := io.ReadAll(conn)
		if err != nil {
			return err.Error()
		}
		return fmt.Sprintf("%d bytes; %s", len(all), waited(start, head-0.1))
	},
	// So does a handshake that comes a byte at a time.
	"trickle": func(c client) string {
		hello := c.greeting()
		start := time.Now()
		conn := c.plain()
		done := make(chan struct{})
		go func() {
			io.ReadAll(conn)
			close(done)
		}()
		for i := 0; ; i++ {
			// The last byte is never sent, so the handshake is not over.
			if i < len(hello)-1 {
				conn.Write(hello[i : i+1])
			}
			select {
			case <-done:
				return waited(start, head-0.1)
			case <-time.After(100 * time.Millisecond):
			}
		}
	},
	// A connection that rests between two requests is closed, and says so.
	"idle": func(c client) string {
		conn := c.secure()
		start := time.Now()
		io.WriteString(conn, request)
		conn.Read(make([]byte, 1000))
		_, how := end(conn)
		return how + "; " + waited(start, head-0.1)
	},
	// Who has begun is answered, and nobody new gets in.
	"last": func(c client) string {
		conn := c.secure()
		io.WriteString(conn, "GET /slow HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n")
		fmt.Println("asked")
		first, how := end(conn)
		_, err := net.Dial("tcp", c.address)
		return fmt.Sprintf("%s; %s; refused=%t", first, how, err != nil)
	},
}

func main() {
	if os.Args[1] == "serve" {
		serve(os.Args[2], os.Args[3], os.Args[4])
		return
	}
	pem, err := os.ReadFile(os.Args[3])
	must(err)
	roots := x509.NewCertPool()
	roots.AppendCertsFromPEM(pem)
	v := versions[os.Args[5]]
	c := client{"127.0.0.1:" + os.Args[2], &tls.Config{RootCAs: roots, ServerName: os.Args[4], MinVersion: v, MaxVersion: v, ClientSessionCache: tls.NewLRUClientSessionCache(8), NextProtos: []string{"h2", "http/1.1"}}}
	fmt.Println(does[os.Args[6]](c))
}
