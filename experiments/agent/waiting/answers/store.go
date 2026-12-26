package main

import (
	"bufio"
	"fmt"
	"net"
	"strconv"
	"strings"
	"sync"
	"time"
)

type value struct {
	text string
	ends time.Time
}

var (
	mu     sync.Mutex
	values = map[string]value{}
	came   = map[string]chan bool{}
)

// These three are called with the lock held.
func get(key string) (string, bool) {
	v, ok := values[key]
	if ok && !v.ends.IsZero() && !time.Now().Before(v.ends) {
		delete(values, key)
		return "", false
	}
	return v.text, ok
}

func set(key string, v value) {
	values[key] = v
	if c := came[key]; c != nil {
		close(c)
		delete(came, key)
	}
}

func news(key string) chan bool {
	if came[key] == nil {
		came[key] = make(chan bool)
	}
	return came[key]
}

func answer(w []string) string {
	mu.Lock()
	defer mu.Unlock()
	number := func(i int) (int, bool) { n, err := strconv.Atoi(w[i]); return n, err == nil }
	switch {
	case len(w) == 2 && w[0] == "get":
		if v, ok := get(w[1]); ok {
			return v
		}
		return "none"
	case len(w) == 2 && w[0] == "del":
		if _, ok := get(w[1]); !ok {
			return "none"
		}
		delete(values, w[1])
		return "ok"
	case len(w) == 3 && w[0] == "set":
		set(w[1], value{text: w[2]})
		return "ok"
	case len(w) == 4 && w[0] == "set":
		ms, ok := number(3)
		if !ok {
			return "error"
		}
		set(w[1], value{w[2], time.Now().Add(time.Duration(ms) * time.Millisecond)})
		return "ok"
	case len(w) == 3 && w[0] == "add":
		n, ok := number(2)
		old, there := get(w[1])
		m, err := strconv.Atoi(old)
		if !ok || there && err != nil {
			return "error"
		}
		set(w[1], value{text: strconv.Itoa(n + m), ends: values[w[1]].ends})
		return strconv.Itoa(n + m)
	case len(w) == 3 && w[0] == "wait":
		ms, ok := number(2)
		if !ok {
			return "error"
		}
		over := time.After(time.Duration(ms) * time.Millisecond)
		for {
			if v, ok := get(w[1]); ok {
				return v
			}
			c := news(w[1])
			mu.Unlock()
			select {
			case <-c:
				mu.Lock()
			case <-over:
				mu.Lock()
				return "none"
			}
		}
	}
	return "error"
}

func session(c net.Conn) {
	defer c.Close()
	in := bufio.NewScanner(c)
	for in.Scan() {
		if _, err := fmt.Fprintln(c, answer(strings.Fields(in.Text()))); err != nil {
			return
		}
	}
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
