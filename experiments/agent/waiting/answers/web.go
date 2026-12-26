package main

import (
	"bufio"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"os"
	"strconv"
	"strings"
	"sync"
	"time"
)

var (
	mu    sync.Mutex
	total int
)

func answer(r *http.Request) (int, string) {
	name, hello := strings.CutPrefix(r.URL.Path, "/hello/")
	get := r.Method == "GET"
	switch {
	case hello && get:
		return 200, "hello " + name + "\n"
	case r.URL.Path == "/slow" && get:
		time.Sleep(300 * time.Millisecond)
		return 200, "done\n"
	case r.URL.Path == "/count" && get:
		mu.Lock()
		defer mu.Unlock()
		return 200, fmt.Sprintln(total)
	case r.URL.Path == "/count" && r.Method == "POST":
		body, err := io.ReadAll(r.Body)
		if errors.Is(err, os.ErrDeadlineExceeded) {
			return 408, "too slow\n"
		}
		n, err := strconv.Atoi(strings.TrimSpace(string(body)))
		if err != nil {
			return 400, "no number\n"
		}
		mu.Lock()
		defer mu.Unlock()
		total += n
		return 200, fmt.Sprintln(total)
	case hello || r.URL.Path == "/slow" || r.URL.Path == "/count":
		return 405, "not like this\n"
	}
	return 404, "nothing here\n"
}

func session(c net.Conn) {
	defer c.Close()
	begun := time.Now()
	c.SetReadDeadline(begun.Add(time.Second))
	code, body := 400, "no request\n"
	r, err := http.ReadRequest(bufio.NewReader(c))
	if err == nil {
		code, body = answer(r)
	} else if time.Since(begun) >= time.Second {
		code, body = 408, "too slow\n"
	}
	fmt.Fprintf(c, "HTTP/1.1 %d %s\r\nConnection: close\r\nContent-Length: %d\r\n\r\n%s", code, http.StatusText(code), len(body), body)
}

func main() {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		panic(err)
	}
	fmt.Printf("port %d\n", l.Addr().(*net.TCPAddr).Port)
	for {
		c, err := l.Accept()
		if err != nil {
			panic(err)
		}
		go session(c)
	}
}
