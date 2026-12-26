// What `times.wave` does, with Go's regexp.
package main

import (
	"fmt"
	"os"
	"regexp"
	"strings"
	"time"
)

func inAll(p *regexp.Regexp, s string) (n int) {
	if p.NumSubexp() == 0 {
		for _, m := range p.FindAllStringIndex(s, -1) {
			n += 1 + m[1] - m[0]
		}
		return n
	}
	for _, m := range p.FindAllStringSubmatchIndex(s, -1) {
		n += 1 + m[1] - m[0]
	}
	return n
}

func inLines(p *regexp.Regexp, s string) (n int) {
	for l := range strings.Lines(s) {
		if m := p.FindStringSubmatchIndex(strings.TrimSuffix(l, "\n")); m != nil {
			n += 1 + m[1] - m[0]
		}
	}
	return n
}

func main() {
	data, err := os.ReadFile(os.Args[2])
	if err != nil {
		panic(err)
	}
	s := string(data)
	how := map[string]func(*regexp.Regexp, string) int{"all": inAll, "lines": inLines}[os.Args[1]]
	for _, a := range os.Args[3:] {
		p, n, best := regexp.MustCompile(a), 0, time.Hour
		for range 5 {
			from := time.Now()
			n = how(p, s)
			best = min(best, time.Since(from))
		}
		fmt.Println(n, best.Microseconds())
	}
}
