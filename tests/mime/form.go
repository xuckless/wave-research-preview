// Reads the same cases as `form.wave` with Go's `mime` and `mime/multipart`, and gives names of files as they were sent.
package main

import (
	"bufio"
	"bytes"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"io"
	"mime"
	"mime/multipart"
	"os"
	"sort"
)

func read(kind string, form []byte) string {
	name, params, err := mime.ParseMediaType(kind)
	if err != nil || name != "multipart/form-data" {
		return "err"
	}
	r := multipart.NewReader(bytes.NewReader(form), params["boundary"])
	out := "ok"
	for {
		p, err := r.NextRawPart()
		if err == io.EOF {
			return out
		}
		if err != nil {
			return "err"
		}
		data, err := io.ReadAll(p)
		if err != nil {
			return "err"
		}
		_, said, _ := mime.ParseMediaType(p.Header.Get("Content-Disposition"))
		file := "-"
		if s, ok := said["filename"]; ok {
			file = hex.EncodeToString([]byte(s))
		}
		of := "text/plain"
		if s := p.Header.Get("Content-Type"); s != "" {
			of, _, _ = mime.ParseMediaType(s)
		}
		out += fmt.Sprintf(" %x,%s,%x,%x", p.FormName(), file, of, data)
	}
}

func readType(kind string) string {
	name, params, err := mime.ParseMediaType(kind)
	if err != nil {
		return "err"
	}
	keys := []string{}
	for k := range params {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	out := fmt.Sprintf("ok %x", name)
	for _, k := range keys {
		out += fmt.Sprintf(" %x,%x", k, params[k])
	}
	return out
}

func main() {
	data, err := os.ReadFile(os.Args[1])
	if err != nil {
		panic(err)
	}
	out := bufio.NewWriter(os.Stdout)
	defer out.Flush()
	for at := 0; at < len(data); {
		middle := at + 13 + int(binary.LittleEndian.Uint32(data[at+5:]))
		end := middle + int(binary.LittleEndian.Uint32(data[at+9:]))
		kind := string(data[at+13 : middle])
		if data[at] == 0 {
			fmt.Fprintln(out, read(kind, data[middle:end]))
		} else {
			fmt.Fprintln(out, readType(kind))
		}
		at = end
	}
}
