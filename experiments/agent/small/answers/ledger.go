package main

import (
	"fmt"
	"os"
	"sort"
	"strconv"
	"strings"
)

func bad() {
	fmt.Fprintln(os.Stderr, "bad ledger")
	os.Exit(2)
}

func main() {
	balances := map[string]int{}
	for _, t := range strings.Split(os.Args[1], ",") {
		from, rest, ok := strings.Cut(t, ">")
		to, text, ok2 := strings.Cut(rest, ":")
		n, err := strconv.Atoi(text)
		if !ok || !ok2 || err != nil || from == "" || to == "" {
			bad()
		}
		balances[from] -= n
		balances[to] += n
	}
	names := []string{}
	for name := range balances {
		names = append(names, name)
	}
	sort.Strings(names)
	for _, name := range names {
		fmt.Printf("%s: %d\n", name, balances[name])
	}
}
