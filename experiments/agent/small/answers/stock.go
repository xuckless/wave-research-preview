package main

import (
	"fmt"
	"os"
	"strconv"
	"strings"
)

func quit(why string, code int) {
	fmt.Fprintln(os.Stderr, why)
	os.Exit(code)
}

func main() {
	stock, order := map[string]int{}, []string{}
	for _, command := range strings.Split(os.Args[1], ";") {
		parts := strings.Fields(command)
		if len(parts) == 1 && parts[0] == "show" {
			out := []string{}
			for _, name := range order {
				out = append(out, fmt.Sprintf("%s=%d", name, stock[name]))
			}
			if len(out) == 0 {
				out = append(out, "empty")
			}
			fmt.Println(strings.Join(out, " "))
			continue
		}
		if len(parts) != 3 {
			quit("malformed", 2)
		}
		n, err := strconv.Atoi(parts[2])
		if err != nil {
			quit("malformed", 2)
		}
		name := parts[1]
		switch parts[0] {
		case "add":
			if _, ok := stock[name]; !ok {
				order = append(order, name)
			}
			stock[name] += n
		case "take":
			if n > stock[name] {
				quit("too few", 3)
			}
			stock[name] -= n
		default:
			quit("malformed", 2)
		}
	}
}
