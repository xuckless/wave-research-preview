package main

import (
	"errors"
	"fmt"
	"io"
	"net"
	"os"
	"sync"
	"sync/atomic"
	"time"
)

const patience = 700 * time.Millisecond

func session(c *net.TCPConn, addr string) {
	defer c.Close()
	out, err := net.Dial("tcp", addr)
	if err != nil {
		fmt.Println("unreachable")
		return
	}
	s := out.(*net.TCPConn)
	defer s.Close()
	var last, up, down atomic.Int64
	last.Store(time.Now().UnixNano())
	var once sync.Once
	why := "closed"
	end := func(reason string) { once.Do(func() { why = reason; c.Close(); s.Close() }) }
	var both sync.WaitGroup
	pass := func(from, to *net.TCPConn, count *atomic.Int64) {
		defer both.Done()
		buf := make([]byte, 65536)
		for {
			n, err := from.Read(buf)
			if n > 0 {
				last.Store(time.Now().UnixNano())
				if _, err := to.Write(buf[:n]); err != nil {
					end("broken")
					return
				}
				last.Store(time.Now().UnixNano())
				count.Add(int64(n))
			}
			if errors.Is(err, io.EOF) {
				to.CloseWrite()
				return
			}
			if err != nil {
				end("broken")
				return
			}
		}
	}
	both.Add(2)
	go pass(c, s, &up)
	go pass(s, c, &down)
	over := make(chan bool)
	go func() {
		for {
			left := patience - time.Duration(time.Now().UnixNano()-last.Load())
			if left <= 0 {
				end("idle")
				return
			}
			select {
			case <-time.After(left):
			case <-over:
				return
			}
		}
	}()
	both.Wait()
	close(over)
	once.Do(func() {})
	if why == "broken" {
		fmt.Println(why)
	} else {
		fmt.Println(why, up.Load(), down.Load())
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
		go session(c.(*net.TCPConn), os.Args[1])
	}
}
