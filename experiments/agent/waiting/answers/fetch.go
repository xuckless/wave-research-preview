package main

import (
	"bytes"
	"context"
	"fmt"
	"io"
	"net"
	"os"
	"strconv"
	"strings"
	"time"
)

func try(ctx context.Context, addr, name string) string {
	ctx, cancel := context.WithTimeout(ctx, 500*time.Millisecond)
	defer cancel()
	var d net.Dialer
	c, err := d.DialContext(ctx, "tcp", addr)
	if err != nil {
		return ""
	}
	defer c.Close()
	stop := context.AfterFunc(ctx, func() { c.Close() })
	defer stop()
	fmt.Fprintf(c, "%s\n", name)
	data, err := io.ReadAll(c)
	if err != nil {
		return ""
	}
	first, body, whole := bytes.Cut(data, []byte("\n"))
	switch {
	case whole && string(first) == "ok":
		return fmt.Sprint("ok ", len(body))
	case whole && string(first) == "no":
		return "no"
	}
	return ""
}

func fetch(ctx context.Context, addr, name string) string {
	for pause := 100 * time.Millisecond; ; pause *= 2 {
		if r := try(ctx, addr, name); r != "" {
			return r
		}
		if pause > 400*time.Millisecond {
			return "failed"
		}
		select {
		case <-time.After(pause):
		case <-ctx.Done():
			return "late"
		}
	}
}

func main() {
	most, _ := strconv.Atoi(os.Args[1])
	deadline, _ := strconv.Atoi(os.Args[2])
	data, err := os.ReadFile(os.Args[3])
	if err != nil {
		panic(err)
	}
	lines := strings.Split(strings.TrimSpace(string(data)), "\n")
	if lines[0] == "" {
		return
	}
	ctx, cancel := context.WithTimeout(context.Background(), time.Duration(deadline)*time.Millisecond)
	defer cancel()
	type result struct {
		i    int
		text string
	}
	results := make(chan result, len(lines))
	go func() {
		free := make(chan bool, most)
		for i, line := range lines {
			select {
			case free <- true:
			case <-ctx.Done():
				return
			}
			go func() {
				addr, name, _ := strings.Cut(line, " ")
				r := fetch(ctx, addr, name)
				if ctx.Err() == nil {
					results <- result{i, r}
				}
				<-free
			}()
		}
	}()
	out := make([]string, len(lines))
	for i := range out {
		out[i] = "late"
	}
wait:
	for range lines {
		select {
		case r := <-results:
			out[r.i] = r.text
		case <-ctx.Done():
			break wait
		}
	}
	code := 0
	for i, line := range lines {
		_, name, _ := strings.Cut(line, " ")
		fmt.Println(name, out[i])
		if !strings.HasPrefix(out[i], "ok") {
			code = 1
		}
	}
	os.Exit(code)
}
