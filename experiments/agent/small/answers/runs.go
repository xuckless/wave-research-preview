package main

import (
	"fmt"
	"os"
)

func main() {
	s, out := os.Args[1], ""
	for i := 0; i < len(s); {
		j := i
		for j < len(s) && s[j] == s[i] {
			j++
		}
		out += fmt.Sprintf("%d%c", j-i, s[i])
		i = j
	}
	fmt.Println(out)
}
