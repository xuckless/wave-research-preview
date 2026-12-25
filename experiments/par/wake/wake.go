package main

import ("fmt"; "os"; "runtime"; "time")

func main() {
	const rounds = 100000
	a, b := make(chan int), make(chan int)
	locked := len(os.Args) > 1
	go func() {
		if locked { runtime.LockOSThread() }
		for i := 0; i < rounds; i++ { a <- <-b }
	}()
	if locked { runtime.LockOSThread() }
	from := time.Now()
	for i := 0; i < rounds; i++ { b <- i; <-a }
	fmt.Println("go", locked, time.Since(from).Nanoseconds()/rounds/2, "ns")
}
