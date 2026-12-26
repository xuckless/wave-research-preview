// Go listens itself, on stacks and threads of its own, and lives through a nil pointer in its own code.
package main

// #include "given.h"
import "C"
import (
	"fmt"
	"os"
	"strconv"
	"sync"
)

type point struct{ x int }

func nothing(p *point) (n int) {
	defer func() { recover() }()
	return p.x
}

func main() {
	if os.Args[1] != "untold" {
		C.given_tell_crashes()
	}
	var all sync.WaitGroup
	for i := 0; i < 8; i++ {
		all.Add(1)
		go func() {
			defer all.Done()
			for j := 0; j < 50; j++ {
				nothing(nil)
			}
		}()
	}
	all.Wait()
	how, _ := strconv.Atoi(os.Args[2])
	if how == -4 {
		// A trap here is one failed call, and the goroutines go on.
		var half C.int64_t = 7
		if C.given_half_of(3, &half) != C.given_trapped || half != 7 || C.given_half_of(8, &half) != C.given_ok || half != 4 {
			os.Exit(3)
		}
		return
	}
	if how < 0 {
		C.given_half(C.int64_t(how))
	}
	fmt.Println(C.given_harm(C.int(how)))
}
