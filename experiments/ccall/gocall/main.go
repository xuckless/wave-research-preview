package main

/*
#include <stdint.h>
static __attribute__((noinline)) int64_t lib_add(int64_t a, int64_t b) { return (a ^ 0x55) + b; }
*/
import "C"
import ("fmt"; "time")

//go:noinline
func goAdd(a, b int64) int64 { return (a ^ 0x55) + b }

func main() {
	const n = 20000000
	best, bg := 1e18, 1e18
	var t C.int64_t
	var g int64
	for r := 0; r < 5; r++ {
		s := time.Now()
		for i := 0; i < n; i++ { t = C.lib_add(t, C.int64_t(i)) }
		if e := float64(time.Since(s).Nanoseconds()) / n; e < best { best = e }
		s = time.Now()
		for i := 0; i < n; i++ { g = goAdd(g, int64(i)) }
		if e := float64(time.Since(s).Nanoseconds()) / n; e < bg { bg = e }
	}
	fmt.Printf("cgo call %.2f ns   plain Go call %.2f ns   (%d %d)\n", best, bg, t, g)
}
