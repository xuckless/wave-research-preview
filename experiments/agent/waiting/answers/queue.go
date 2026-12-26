package main

import (
	"fmt"
	"os"
	"strconv"
	"strings"
	"time"
)

type job struct {
	id, kind string
	ms, try  int
}

func main() {
	workers, _ := strconv.Atoi(os.Args[1])
	data, err := os.ReadFile(os.Args[2])
	if err != nil {
		panic(err)
	}
	var queue []job
	var stop <-chan time.Time
	for _, line := range strings.Split(string(data), "\n") {
		f := strings.Fields(line)
		if len(f) == 2 {
			ms, _ := strconv.Atoi(f[1])
			stop = time.After(time.Duration(ms) * time.Millisecond)
		} else if len(f) == 3 {
			ms, _ := strconv.Atoi(f[1])
			queue = append(queue, job{f[0], f[2], ms, 1})
		}
	}
	total, busy, done, failed := len(queue), 0, 0, 0
	ended := make(chan job)
	stopped := false
	for {
		for !stopped && busy < workers && len(queue) > 0 {
			j := queue[0]
			queue = queue[1:]
			busy++
			go func() {
				time.Sleep(time.Duration(j.ms) * time.Millisecond)
				ended <- j
			}()
		}
		if busy == 0 {
			break
		}
		select {
		case <-stop:
			stopped = true
		case j := <-ended:
			busy--
			if j.kind == "ok" || j.kind == "flaky" && j.try == 2 {
				fmt.Println(j.id, "done", j.try)
				done++
			} else if j.try == 3 {
				fmt.Println(j.id, "failed")
				failed++
			} else {
				j.try++
				queue = append(queue, j)
			}
		}
	}
	fmt.Printf("done %d, failed %d, left %d\n", done, failed, total-done-failed)
}
