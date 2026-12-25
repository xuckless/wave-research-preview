// 4,000 naps of 1 ms, 16 at a time for each thread, five times over.
package main

import (
	"fmt"
	"runtime"
	"sync"
	"sync/atomic"
	"time"
)

func main() {
	for range 5 {
		start := time.Now()
		var next atomic.Int64
		var all sync.WaitGroup
		for range 16 * runtime.GOMAXPROCS(0) {
			all.Go(func() {
				for next.Add(1) <= 4000 {
					time.Sleep(time.Millisecond)
				}
			})
		}
		all.Wait()
		fmt.Println(time.Since(start).Microseconds())
	}
}
