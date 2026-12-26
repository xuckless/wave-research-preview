package main

import (
	"fmt"
	"os"
	"runtime"
	"strconv"
	"sync/atomic"
	"time"
)

func main() {
	count, _ := strconv.Atoi(os.Args[1])
	var all atomic.Int64
	for i := 0; i < count; i++ {
		go func() {
			c := make(chan int, 1)
			for {
				c <- 1
				<-c
				all.Add(1)
			}
		}()
	}
	var most int64
	var sum, worst time.Duration
	const rounds = 200
	for i := 0; i < rounds; i++ {
		before, start := all.Load(), time.Now()
		runtime.Gosched()
		took := time.Since(start)
		sum += took
		most = max(most, all.Load()-before)
		worst = max(worst, took)
	}
	fmt.Printf("%d busy: at most %d messages in between, %v on average, %v at most\n", count, most, sum/rounds, worst)
}
