package main

import (
	"fmt"
	"os"
)

func main() {
	across, up := []int{0, 1, 0, -1}, []int{1, 0, -1, 0}
	x, y, facing := 0, 0, 0
	seen := map[[2]int]bool{{0, 0}: true}
	for _, c := range os.Args[1] {
		switch c {
		case 'F':
			x += across[facing]
			y += up[facing]
		case 'B':
			x -= across[facing]
			y -= up[facing]
		case 'R':
			facing = (facing + 1) % 4
		case 'L':
			facing = (facing + 3) % 4
		default:
			fmt.Fprintln(os.Stderr, "unknown command")
			os.Exit(2)
		}
		seen[[2]int{x, y}] = true
	}
	fmt.Printf("%d %d %c %d\n", x, y, "NESW"[facing], len(seen))
}
