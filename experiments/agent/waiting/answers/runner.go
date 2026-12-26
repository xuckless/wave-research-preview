package main

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"strconv"
	"strings"
	"time"
)

type result struct {
	text string
	good bool
}

func run(words []string) result {
	name := words[0]
	ms, _ := strconv.Atoi(words[1])
	ctx, cancel := context.WithTimeout(context.Background(), time.Duration(ms)*time.Millisecond)
	defer cancel()
	out, err := exec.CommandContext(ctx, words[2], words[3:]...).Output()
	var ended *exec.ExitError
	if ctx.Err() != nil {
		return result{"== " + name + ": too slow\n", false}
	}
	if err != nil && !errors.As(err, &ended) {
		return result{"== " + name + ": cannot start\n", false}
	}
	code := 0
	if ended != nil {
		code = ended.ExitCode()
	}
	text := string(out)
	if text != "" && !strings.HasSuffix(text, "\n") {
		text += "\n"
	}
	return result{fmt.Sprintf("== %s: exit %d\n%s", name, code, text), code == 0}
}

func main() {
	most, _ := strconv.Atoi(os.Args[1])
	data, err := os.ReadFile(os.Args[2])
	if err != nil {
		panic(err)
	}
	lines := strings.Split(strings.TrimSpace(string(data)), "\n")
	results := make([]chan result, len(lines))
	for i := range results {
		results[i] = make(chan result, 1)
	}
	go func() {
		free := make(chan bool, most)
		for i, l := range lines {
			free <- true
			go func() {
				results[i] <- run(strings.Split(l, " "))
				<-free
			}()
		}
	}()
	good := 0
	for _, r := range results {
		got := <-r
		fmt.Print(got.text)
		if got.good {
			good++
		}
	}
	fmt.Printf("%d of %d ended well\n", good, len(lines))
	if good < len(lines) {
		os.Exit(1)
	}
}
