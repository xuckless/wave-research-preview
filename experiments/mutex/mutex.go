// See mutex.wave.
package main

import (
	"fmt"
	"sync"
	"time"
)

var (
	m sync.Mutex
	n int64
)

func take(times int64) {
	for i := int64(0); i < times; i++ {
		m.Lock()
		n++
		m.Unlock()
	}
}

func main() {
	const times = 10_000_000
	began := time.Now()
	take(times)
	free := time.Since(began).Nanoseconds()
	began = time.Now()
	var all sync.WaitGroup
	for i := 0; i < 4; i++ {
		all.Add(1)
		go func() { take(times); all.Done() }()
	}
	all.Wait()
	shared := time.Since(began).Nanoseconds()
	if n != 5*times {
		panic("lost")
	}
	fmt.Println(free*1000/times, shared*1000/(4*times))
}
