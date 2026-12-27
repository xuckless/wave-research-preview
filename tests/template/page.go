// Fills the same cases as `page.wave` with Go's `html/template`, once `pages.py` has put them in its words.
package main

import (
	"bufio"
	"encoding/json"
	"html/template"
	"os"
	"strings"
)

type source struct{ Name, Text string }
type page struct {
	Name    string
	Sources []source
	Values  any
}

func filled(p page) (string, error) {
	all := template.New("").Option("missingkey=error")
	for _, s := range p.Sources {
		if _, err := all.New(s.Name).Parse(s.Text); err != nil {
			return "", err
		}
	}
	var out strings.Builder
	err := all.ExecuteTemplate(&out, p.Name, p.Values)
	return out.String(), err
}

func main() {
	f, err := os.Open(os.Args[1])
	if err != nil {
		panic(err)
	}
	in := json.NewDecoder(bufio.NewReader(f))
	out := json.NewEncoder(os.Stdout)
	for in.More() {
		var p page
		if err := in.Decode(&p); err != nil {
			panic(err)
		}
		if s, err := filled(p); err != nil {
			out.Encode([]string{"err", err.Error()})
		} else {
			out.Encode([]string{"ok", s})
		}
	}
}
