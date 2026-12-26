// What Go's net/http finds and writes, in the words of `core.wave`.
//
//	core read FILE
//	core write FILE
package main

import (
	"bufio"
	"bytes"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"os"
	"sort"
	"strings"
)

func said(first string, major, minor int, stays bool, header http.Header, body io.Reader) (string, error) {
	var fields []string
	for name, values := range header {
		if name == "Connection" && first[0] < 'A' {
			continue
		}
		for _, v := range values {
			fields = append(fields, hex.EncodeToString([]byte(strings.ToLower(name)))+"="+hex.EncodeToString([]byte(v)))
		}
	}
	sort.Strings(fields)
	all, err := io.ReadAll(body)
	if major != 1 {
		return "", fmt.Errorf("version %d", major)
	}
	return fmt.Sprintf("%x %d %v %s %x", first, minor, minor == 1 && stays, strings.Join(fields, ","), all), err
}

// An error may quote the message, and `|` stands between the parts of an answer.
func words(err error) string { return strings.ReplaceAll(err.Error(), "|", "/") }

func requests(in *bufio.Reader) string {
	out := ""
	for {
		// Go's server passes over this too, but behind a POST alone.
		if start, _ := in.Peek(2); string(start) == "\r\n" {
			in.Discard(2)
		}
		if _, err := in.Peek(1); err != nil {
			return out + "over"
		}
		r, err := http.ReadRequest(in)
		if err != nil {
			return out + words(err)
		}
		path := r.URL.EscapedPath()
		if _, rest, found := strings.Cut(r.RequestURI, "//"); found && !strings.HasPrefix(r.RequestURI, "/") {
			// As it was sent.
			rest, _, _ = strings.Cut(rest, "?")
			_, path, found = strings.Cut(rest, "/")
			path = "/" + path
		} else {
			path, _, _ = strings.Cut(r.RequestURI, "?")
		}
		one, err := said(fmt.Sprintf("%s %s %s %s %s", r.Method, r.RequestURI, path, r.URL.RawQuery, r.Host), r.ProtoMajor, r.ProtoMinor, !r.Close, r.Header, r.Body)
		if err != nil {
			return out + words(err)
		}
		out += one + "|"
		if r.Close {
			return out + "over"
		}
	}
}

func reply(in *bufio.Reader, method string) string {
	if _, err := in.Peek(1); err != nil {
		return "over"
	}
	for {
		r, err := http.ReadResponse(in, &http.Request{Method: method})
		if err != nil {
			return words(err)
		}
		if r.StatusCode < 200 && r.StatusCode != 101 {
			continue
		}
		one, err := said(fmt.Sprint(r.StatusCode), r.ProtoMajor, r.ProtoMinor, !r.Close, r.Header, r.Body)
		if err != nil {
			return words(err)
		}
		return one + "|over"
	}
}

type asked struct {
	Method, Target, Size string
	Status               int
	Fields               []struct{ Name, Value string }
	Parts                []string
}

// A body whose length Go is not told.
type unknown struct{ io.Reader }

func write(a asked) []byte {
	header := http.Header{}
	for _, f := range a.Fields {
		header.Add(f.Name, f.Value)
	}
	all := strings.Join(a.Parts, "")
	var out bytes.Buffer
	if a.Status == 0 {
		var body io.Reader = strings.NewReader(all)
		if a.Size == "chunks" {
			body = unknown{body}
		} else if a.Size == "nothing" {
			body = nil
		}
		r, err := http.NewRequest(a.Method, "http://a.b:80"+a.Target, body)
		if err != nil {
			panic(err)
		}
		// Go adds its own name otherwise.
		header.Set("User-Agent", "")
		r.Header = header
		if err := r.Write(&out); err != nil {
			panic(err)
		}
		return out.Bytes()
	}
	r := http.Response{StatusCode: a.Status, ProtoMajor: 1, ProtoMinor: 1, Header: header, Request: &http.Request{Method: a.Method}, Body: io.NopCloser(strings.NewReader(all)), ContentLength: int64(len(all))}
	if a.Size == "chunks" {
		r.ContentLength, r.TransferEncoding = -1, []string{"chunked"}
	}
	if err := r.Write(&out); err != nil {
		panic(err)
	}
	return out.Bytes()
}

func main() {
	file, err := os.Open(os.Args[2])
	if err != nil {
		panic(err)
	}
	out := bufio.NewWriter(os.Stdout)
	defer out.Flush()
	in := bufio.NewScanner(file)
	in.Buffer(nil, 1<<22)
	for in.Scan() {
		if os.Args[1] == "write" {
			var a asked
			if err := json.Unmarshal(in.Bytes(), &a); err != nil {
				panic(err)
			}
			fmt.Fprintf(out, "%x\n", write(a))
			continue
		}
		kind, data, _ := strings.Cut(in.Text(), " ")
		message, _ := hex.DecodeString(data)
		from := bufio.NewReader(bytes.NewReader(message))
		if kind == "requests" {
			fmt.Fprintln(out, strings.ReplaceAll(requests(from), "\n", " "))
		} else {
			fmt.Fprintln(out, strings.ReplaceAll(reply(from, kind), "\n", " "))
		}
	}
}
