// examples/cores.wave in Go: a line comes, a hash of it goes back.
package main

import (
	"fmt"
	"net"
)

func hash(line []byte) int64 {
	h := int64(7)
	for range 2000 {
		for _, b := range line {
			h = h*31 ^ int64(b)
		}
	}
	return h
}

func session(c net.Conn) {
	defer c.Close()
	var line []byte
	got := make([]byte, 4096)
	for {
		n, err := c.Read(got)
		if err != nil {
			return
		}
		for _, b := range got[:n] {
			if b != '\n' {
				line = append(line, b)
				continue
			}
			if _, err := fmt.Fprintf(c, "%d\n", hash(line)); err != nil {
				return
			}
			line = line[:0]
		}
	}
}

func main() {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		panic(err)
	}
	fmt.Println("port", l.Addr().(*net.TCPAddr).Port)
	for {
		c, err := l.Accept()
		if err != nil {
			panic(err)
		}
		go session(c)
	}
}
