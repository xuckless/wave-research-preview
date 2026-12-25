// The Go rival. `server echo|http one|all` listens on a free loopback port and prints it: one goroutine per
// connection, net/http for HTTP. `server spawn|channel|wait|crowd one` times tasks without io and prints seconds and a check sum.
package main

import (
	"fmt"
	"io"
	"net"
	"net/http"
	"os"
	"runtime"
	"sync"
	"time"
)

const (
	buffer   = 16384 // the same in all three servers
	tasks    = 1_000_000
	batch    = 10_000
	capacity = 128
)

var modes = map[string]func(){
	"echo":    func() { echo(listen()) },
	"http":    func() { serveHTTP(listen()) },
	"spawn":   func() { timed(spawn) },
	"channel": func() { timed(channel) },
	"wait":    func() { timed(func() uint64 { return wait(250, 400) }) },
	"crowd":   func() { timed(func() uint64 { return wait(1, 100_000) }) },
}

func listen() net.Listener {
	l, err := net.Listen("tcp4", "127.0.0.1:0")
	if err != nil {
		panic(err)
	}
	fmt.Println(l.Addr().(*net.TCPAddr).Port)
	return l
}

func echo(l net.Listener) {
	for {
		c, err := l.Accept()
		if err != nil {
			continue
		}
		go func() {
			defer c.Close()
			b := make([]byte, buffer)
			for {
				n, err := c.Read(b)
				if n == 0 || err != nil && err != io.EOF {
					return
				}
				if _, err := c.Write(b[:n]); err != nil {
					return
				}
			}
		}()
	}
}

func serveHTTP(l net.Listener) {
	body := []byte("Hello, World!")
	panic(http.Serve(l, http.HandlerFunc(func(w http.ResponseWriter, _ *http.Request) {
		w.Header().Set("Content-Type", "text/plain")
		w.Write(body)
	})))
}

func timed(work func() uint64) {
	start := time.Now()
	sum := work()
	fmt.Println(time.Since(start).Seconds(), sum)
}

func spawn() (sum uint64) {
	results := make([]uint64, batch)
	for first := 0; first < tasks; first += batch {
		var wait sync.WaitGroup
		wait.Add(batch)
		for i := range batch {
			go func() {
				results[i] = uint64(first + i)
				wait.Done()
			}()
		}
		wait.Wait()
		for _, r := range results {
			sum += r
		}
	}
	return
}

func channel() uint64 {
	messages := make(chan uint64, capacity)
	result := make(chan uint64)
	go func() {
		for i := range uint64(tasks) {
			messages <- i
		}
		close(messages)
	}()
	go func() {
		var sum uint64
		for m := range messages {
			sum += m
		}
		result <- sum
	}()
	return <-result
}

// Each waits once: every one is woken by the one before it, and then wakes the next.
func wait(rounds, atATime int) (sum uint64) {
	signal := make(chan struct{}, 1)
	for range rounds {
		var all sync.WaitGroup
		all.Add(atATime + 1)
		for range atATime {
			go func() {
				<-signal
				signal <- struct{}{}
				all.Done()
			}()
		}
		go func() {
			signal <- struct{}{}
			all.Done()
		}()
		all.Wait()
		<-signal
		sum += uint64(atATime)
	}
	return
}

func main() {
	if len(os.Args) != 3 || modes[os.Args[1]] == nil {
		fmt.Fprintln(os.Stderr, "usage: server echo|http|spawn|channel|wait|crowd one|all")
		os.Exit(2)
	}
	if os.Args[2] == "one" {
		runtime.GOMAXPROCS(1)
	}
	modes[os.Args[1]]()
}
