package main

import (
	"fmt"
	"os"
)

func main() {
	s := os.Args[1]
	pairs := map[byte]byte{')': '(', ']': '[', '}': '{'}
	open := []int{}
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '(', '[', '{':
			open = append(open, i)
		case ')', ']', '}':
			if len(open) == 0 {
				fmt.Println(i)
				return
			}
			last := open[len(open)-1]
			open = open[:len(open)-1]
			if s[last] != pairs[s[i]] {
				fmt.Println(i)
				return
			}
		}
	}
	if len(open) > 0 {
		fmt.Println(open[len(open)-1])
		return
	}
	fmt.Println("ok")
}
