// Reads the same documents as `document.wave` with Go's `encoding/xml`, and says what it found in the same way.
package main

import (
	"bufio"
	"bytes"
	"encoding/hex"
	"encoding/json"
	"encoding/xml"
	"io"
	"os"
)

func found(data []byte) any {
	d := xml.NewDecoder(bytes.NewReader(data))
	out := []any{}
	words := ""
	depth := 0
	tell := func(one any) {
		if words != "" {
			out = append(out, words)
			words = ""
		}
		out = append(out, one)
	}
	for {
		t, err := d.Token()
		if err == io.EOF {
			return out
		}
		if err != nil {
			return err.Error()
		}
		switch t := t.(type) {
		case xml.StartElement:
			one := []any{[]string{t.Name.Space, t.Name.Local}}
			for _, a := range t.Attr {
				if a.Name.Space != "xmlns" && !(a.Name.Space == "" && a.Name.Local == "xmlns") {
					one = append(one, []any{[]string{a.Name.Space, a.Name.Local}, a.Value})
				}
			}
			depth++
			tell(one)
		case xml.EndElement:
			depth--
			tell([]string{t.Name.Space, t.Name.Local})
		case xml.CharData:
			if depth > 0 {
				words += string(t)
			}
		}
	}
}

func main() {
	f, err := os.Open(os.Args[1])
	if err != nil {
		panic(err)
	}
	in := json.NewDecoder(bufio.NewReader(f))
	out := json.NewEncoder(os.Stdout)
	for in.More() {
		var c struct{ Data string }
		if err := in.Decode(&c); err != nil {
			panic(err)
		}
		data, err := hex.DecodeString(c.Data)
		if err != nil {
			panic(err)
		}
		out.Encode(found(data))
	}
}
