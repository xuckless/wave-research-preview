// The loops of work.wave in Go: goroutines that take pieces from one counter. go run work.go KERNEL THREADS
package main

import (
	"fmt"
	"math"
	"os"
	"runtime"
	"strconv"
	"sync"
	"sync/atomic"
	"time"
)

var threads int

func parallel(count int, piece func(int)) {
	var next atomic.Int64
	var all sync.WaitGroup
	work := func() {
		for i := int(next.Add(1)) - 1; i < count; i = int(next.Add(1)) - 1 {
			piece(i)
		}
	}
	for t := 1; t < threads && t < count; t++ {
		all.Add(1)
		go func() { defer all.Done(); work() }()
	}
	work()
	all.Wait()
}

func main() {
	name := os.Args[1]
	threads, _ = strconv.Atoi(os.Args[2])
	runtime.GOMAXPROCS(threads)
	const n = 512
	best, came := int64(math.MaxInt64), 0.0
	var round func(r int)
	switch name {
	case "sum":
		v := make([]float64, 16000000)
		for i := range v {
			v[i] = float64(i%1000) * 0.5
		}
		parts := make([]float64, (len(v)+65535)/65536)
		round = func(int) {
			parallel(len(parts), func(p int) {
				s := 0.0
				for _, x := range v[p*65536 : min((p+1)*65536, len(v))] {
					s += x
				}
				parts[p] = s
			})
			came = 0
			for _, p := range parts {
				came += p
			}
		}
	case "scale":
		v := make([]float32, 32000000)
		for i := range v {
			v[i] = float32(i % 1000)
		}
		round = func(r int) {
			k := float32(2)
			if r%2 == 1 {
				k = 0.5
			}
			parallel((len(v)+4095)/4096, func(p int) {
				part := v[p*4096 : min((p+1)*4096, len(v))]
				for i := range part {
					part[i] *= k
				}
			})
			came = float64(v[999])
		}
	case "product":
		a, b, c := make([]float64, n*n), make([]float64, n*n), make([]float64, n*n)
		for i := range a {
			a[i], b[i] = float64(i%7), float64(i%5)
		}
		round = func(int) {
			parallel(n, func(i int) {
				row := c[i*n : i*n+n]
				clear(row)
				for k := 0; k < n; k++ {
					by, from := a[i*n+k], b[k*n:k*n+n]
					for j := range row {
						row[j] += by * from[j]
					}
				}
			})
			came = c[100*n+100]
		}
	case "uneven":
		round = func(int) {
			var found atomic.Int64
			parallel(16000, func(i int) {
				x := int64(i)
				for j := int64(0); j < int64(i); j++ {
					x = (x^(x>>7))*6364136223846793005 + j
				}
				if x&1 == 1 {
					found.Add(1)
				}
			})
			came = float64(found.Load())
		}
	default:
		count, _ := strconv.Atoi(name[5:])
		round = func(int) {
			for t := 0; t < 2000; t++ {
				parallel(count, func(int) {})
			}
		}
	}
	for r := 0; r < 15; r++ {
		from := time.Now()
		round(r)
		took := time.Since(from).Nanoseconds()
		if name[0] == 'e' {
			took /= 2
		}
		best = min(best, took)
	}
	fmt.Println(name, best/1000, came)
}
