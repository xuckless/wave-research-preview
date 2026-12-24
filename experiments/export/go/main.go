package main

// #include "../stats.h"
import "C"
import ("fmt"; "os")

func main() {
	v := []C.double{1, 2, 6}
	var m C.double
	ok := C.stats_mean(&v[0], 3, &m) == 0 && m == 3 && C.stats_mean(nil, 0, &m) == 1
	c := C.stats_counter_new()
	C.stats_counter_add(c, 5)
	ok = ok && C.stats_counter_add(c, 7) == 12
	C.stats_counter_free(c)
	if !ok { fmt.Println("WRONG"); os.Exit(1) }
	fmt.Println("ok")
}
