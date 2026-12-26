package main

import (
	"bufio"
	"fmt"
	"os"
	"strconv"
	"strings"
	"time"
)

type line struct {
	text   string
	result chan string
	bad    chan bool
}

func work(l line) {
	ms, text, found := strings.Cut(l.text, " ")
	n, err := strconv.Atoi(ms)
	if !found || err != nil {
		close(l.bad)
		return
	}
	time.Sleep(time.Duration(n) * time.Millisecond)
	l.result <- strings.Map(func(r rune) rune {
		if r >= 'a' && r <= 'z' {
			return r - 32
		}
		return r
	}, text)
}

func main() {
	workers, _ := strconv.Atoi(os.Args[1])
	f, err := os.Open(os.Args[2])
	if err != nil {
		panic(err)
	}
	todo, order := make(chan line, workers), make(chan line, 100+workers)
	go func() {
		in := bufio.NewScanner(f)
		for in.Scan() {
			l := line{in.Text(), make(chan string, 1), make(chan bool)}
			order <- l
			todo <- l
		}
		close(order)
		close(todo)
	}()
	for range workers {
		go func() {
			for l := range todo {
				work(l)
			}
		}()
	}
	n, size := 0, 0
	for l := range order {
		n++
		select {
		case text := <-l.result:
			fmt.Println(n, text)
			size += len(text)
		case <-l.bad:
			fmt.Fprintf(os.Stderr, "line %d is bad\n", n)
			os.Exit(1)
		}
	}
	fmt.Printf("%d lines, %d bytes\n", n, size)
}
