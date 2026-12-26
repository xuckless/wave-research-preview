// What `ask.wave` does, with Go's regexp.
package main

import (
	"bufio"
	"encoding/json"
	"fmt"
	"os"
	"regexp"
)

func main() {
	data, err := os.ReadFile(os.Args[1])
	if err != nil {
		panic(err)
	}
	var cases [][2]string
	if err := json.Unmarshal(data, &cases); err != nil {
		panic(err)
	}
	out := bufio.NewWriter(os.Stdout)
	defer out.Flush()
	for _, c := range cases {
		p, err := regexp.Compile(c[0])
		if err != nil {
			fmt.Fprintln(out, "refused")
			continue
		}
		fmt.Fprint(out, p.MatchString(c[1]))
		for _, m := range p.FindAllStringSubmatchIndex(c[1], -1) {
			fmt.Fprintf(out, " %d-%d", m[0], m[1])
			for i := 2; i < len(m); i += 2 {
				if m[i] < 0 {
					fmt.Fprint(out, ",-")
				} else {
					fmt.Fprintf(out, ",%d-%d", m[i], m[i+1])
				}
			}
		}
		fmt.Fprintln(out)
	}
}
