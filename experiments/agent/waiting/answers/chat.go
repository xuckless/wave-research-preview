package main

import (
	"bufio"
	"fmt"
	"net"
	"sort"
	"strings"
	"sync"
)

type member struct {
	conn net.Conn
	out  chan string
}

var (
	mu      sync.Mutex
	members = map[string]*member{}
)

// Both are called with the lock held.
func tell(but, line string) {
	var slow []string
	for name, m := range members {
		if name == but {
			continue
		}
		select {
		case m.out <- line:
		default:
			slow = append(slow, name)
		}
	}
	for _, name := range slow {
		leave(name)
	}
}

func leave(name string) {
	if m := members[name]; m != nil {
		delete(members, name)
		close(m.out)
		if len(m.out) == cap(m.out) {
			m.conn.Close()
		}
		tell("", "* "+name+" left")
	}
}

func session(c net.Conn) {
	in := bufio.NewReader(c)
	first, err := in.ReadString('\n')
	if err != nil {
		c.Close()
		return
	}
	name := strings.TrimSpace(first)
	me := &member{c, make(chan string, 1000)}
	mu.Lock()
	if members[name] != nil {
		mu.Unlock()
		fmt.Fprintln(c, "name taken")
		c.Close()
		return
	}
	me.out <- "welcome " + name
	members[name] = me
	tell(name, "* "+name+" joined")
	mu.Unlock()
	go func() {
		for line := range me.out {
			if _, err := fmt.Fprintln(c, line); err != nil {
				break
			}
		}
		c.Close()
	}()
	for {
		line, err := in.ReadString('\n')
		line = strings.TrimRight(line, "\r\n")
		mu.Lock()
		gone := members[name] != me
		if err != nil || line == "/quit" || gone {
			if !gone {
				leave(name)
			}
			mu.Unlock()
			return
		}
		if line == "/who" {
			var names []string
			for n := range members {
				names = append(names, n)
			}
			sort.Strings(names)
			select {
			case me.out <- "members: " + strings.Join(names, " "):
			default:
				leave(name)
			}
		} else {
			tell(name, name+": "+line)
		}
		mu.Unlock()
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
