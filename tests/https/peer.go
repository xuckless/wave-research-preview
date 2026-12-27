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
	"crypto/aes"
	"crypto/cipher"
	"crypto/hkdf"
	"crypto/hmac"
	"crypto/sha256"
	"crypto/sha512"
	"crypto/tls"
	"crypto/x509"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"log"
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

// A connection that keeps what it takes to seal a record of its own on it.
type tap struct {
	net.Conn
	read, log bytes.Buffer
}

func (t *tap) Read(b []byte) (int, error) {
	n, err := t.Conn.Read(b)
	t.read.Write(b[:n])
	return n, err
}

func (c client) tapped() (*tls.Conn, net.Conn, *tap) {
	under := c.plain()
	t := &tap{Conn: under}
	config := c.config.Clone()
	config.ClientSessionCache, config.KeyLogWriter = nil, &t.log
	conn := tls.Client(t, config)
	must(conn.Handshake())
	return conn, under, t
}

// The content type that the header of a TLS 1.2 record has, and what is sealed.
type record struct {
	kind    byte
	content string
}

// The client's first record behind the handshake, sealed with the keys that the connection has for it. RFC 8446, sections
// 5.2 and 7.3, and RFC 5246, sections 5, 6.2.3.3 and 6.3 with RFC 5288.
func (t *tap) seal(state tls.ConnectionState, r record) []byte {
	suite, size := sha256.New, 16
	if strings.HasSuffix(tls.CipherSuiteName(state.CipherSuite), "_SHA384") {
		suite, size = sha512.New384, 32
	}
	secrets := map[string][]string{}
	for _, line := range strings.Split(t.log.String(), "\n") {
		if f := strings.Fields(line); len(f) == 3 {
			secrets[f[0]] = f[1:]
		}
	}
	unhex := func(s string) []byte {
		b, err := hex.DecodeString(s)
		must(err)
		return b
	}
	gcm := func(key []byte) cipher.AEAD {
		block, err := aes.NewCipher(key)
		must(err)
		aead, err := cipher.NewGCM(block)
		must(err)
		return aead
	}
	length := func(n int) []byte { return binary.BigEndian.AppendUint16(nil, uint16(n)) }
	if state.Version == tls.VersionTLS13 {
		secret := unhex(secrets["CLIENT_TRAFFIC_SECRET_0"][1])
		expand := func(label string, n int) []byte {
			info := append(length(n), byte(len("tls13 "+label)))
			out, err := hkdf.Expand(suite, secret, string(append(append(info, "tls13 "+label...), 0)), n)
			must(err)
			return out
		}
		aead := gcm(expand("key", size))
		header := append([]byte{23, 3, 3}, length(len(r.content)+aead.Overhead())...)
		return aead.Seal(header, expand("iv", 12), []byte(r.content), header)
	}
	// The random of the server is in its first message, behind the header of the record, of the message and its version.
	seed := append([]byte("key expansion"), t.read.Bytes()[11:43]...)
	seed = append(seed, unhex(secrets["CLIENT_RANDOM"][0])...)
	mac := func(parts ...[]byte) []byte {
		h := hmac.New(suite, unhex(secrets["CLIENT_RANDOM"][1]))
		for _, p := range parts {
			h.Write(p)
		}
		return h.Sum(nil)
	}
	var block []byte
	for a := mac(seed); len(block) < 2*size+8; a = mac(a) {
		block = append(block, mac(a, seed)...)
	}
	aead := gcm(block[:size])
	// The first record was `Finished`, so this one has the number 1.
	number := binary.BigEndian.AppendUint64(nil, 1)
	nonce := append(append([]byte{}, block[2*size:2*size+4]...), number...)
	aad := append(append(append([]byte{}, number...), r.kind, 3, 3), length(len(r.content))...)
	out := append([]byte{r.kind, 3, 3}, length(8+len(r.content)+aead.Overhead())...)
	return aead.Seal(append(out, number...), nonce, []byte(r.content), aad)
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
	// Records that no peer in order sends, each on a connection of its own. All have to be answered in the same way, and none
	// before a pause is over. Some are sealed with the keys of the connection, and are wrong only in what is found in them.
	"forged": func(c client) string {
		junk := strings.Repeat("j", 32)
		raw := map[string]string{
			"a tag that is wrong": "\x17\x03\x03\x00\x20" + junk,
			"too short for a tag": "\x17\x03\x03\x00\x05jjjjj",
			"nothing in it":       "\x17\x03\x03\x00\x00",
			"longer than allowed": "\x17\x03\x03\x49\x00" + strings.Repeat("j", 0x4900),
			"a type outside":      "\x63\x03\x03\x00\x20" + junk,
			// A first byte with its high bit set is read as a header of SSLv2, with the length in the first two bytes.
			"one from before TLS":  "\x80\x20" + junk + junk,
			"a version that is no": "\x17\x05\x05\x00\x20" + junk,
		}
		// What TLS 1.3 finds behind the tag: the content, its type, and as many zeros as whoever sends likes.
		sealed := map[string]record{"a type inside": {23, "x\x99"}, "nothing but padding": {23, strings.Repeat("\x00", 32)}, "too long inside": {23, strings.Repeat("x", 16500) + "\x17"}}
		if c.config.MaxVersion == tls.VersionTLS12 {
			sealed = map[string]record{"a type that nobody knows": {0x63, "x"}}
		}
		type answer struct{ name, said string }
		answers := make(chan answer)
		for name, bytes := range raw {
			go func() {
				conn, under, _ := c.tapped()
				start := time.Now()
				under.Write([]byte(bytes))
				_, how := end(conn)
				answers <- answer{name, how + "; " + waited(start, 9)}
			}()
		}
		for name, r := range sealed {
			go func() {
				conn, under, keys := c.tapped()
				start := time.Now()
				under.Write(keys.seal(conn.ConnectionState(), r))
				_, how := end(conn)
				answers <- answer{name, how + "; " + waited(start, 9)}
			}()
		}
		var others []string
		for range len(raw) + len(sealed) {
			if a := <-answers; a.said != "remote error: tls: bad record MAC; waited" {
				others = append(others, a.name+": "+a.said)
			}
		}
		slices.Sort(others)
		// That the sealing is right: a request sealed in the same way is answered.
		conn, under, keys := c.tapped()
		good := record{23, "GET / HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n"}
		if c.config.MaxVersion == tls.VersionTLS13 {
			good.content += "\x17"
		}
		under.Write(keys.seal(conn.ConnectionState(), good))
		first, _ := end(conn)
		return fmt.Sprintf("%s; sealed here: %s; other answers %q", c.still(), first, others)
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
