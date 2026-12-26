package main

import (
	"bufio"
	"fmt"
	"net"
)

func main() {
	l, _ := net.Listen("tcp", "127.0.0.1:0")
	fmt.Println(l.Addr().(*net.TCPAddr).Port)
	member, _ := l.Accept()
	talker, _ := l.Accept()
	lines, out, end := make(chan string, 1024), make(chan string, 1000), make(chan bool)
	go func() {
		r := bufio.NewReader(talker)
		for {
			s, err := r.ReadString('\n')
			if err != nil {
				close(lines)
				return
			}
			lines <- s
		}
	}()
	go func() {
		defer close(out)
		passed := 0
		for s := range lines {
			select {
			case out <- s:
				passed++
			default:
				fmt.Println("full after", passed)
				return
			}
		}
		fmt.Println("all", passed)
	}()
	go func() {
		for s := range out {
			member.Write([]byte(s))
		}
		close(end)
	}()
	<-end
	member.Close()
}
