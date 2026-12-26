package main

import (
	"bytes"
	"compress/gzip"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"strconv"
)

func main() {
	data, _ := os.ReadFile(os.Args[2])
	rounds, _ := strconv.Atoi(os.Args[3])
	level := 6
	if len(os.Args) > 4 {
		level, _ = strconv.Atoi(os.Args[4])
	}
	sum := 0
	size := func(v any) int {
		switch x := v.(type) {
		case []any:
			return len(x)
		case map[string]any:
			return len(x)
		}
		return 0
	}
	switch os.Args[1] {
	case "values":
		for range rounds {
			var v any
			if err := json.Unmarshal(data, &v); err != nil {
				panic(err)
			}
			sum += size(v)
		}
	case "pieces":
		for range rounds {
			d := json.NewDecoder(bytes.NewReader(data))
			for {
				if _, err := d.Token(); err != nil {
					break
				}
				sum++
			}
		}
	case "write":
		var v any
		json.Unmarshal(data, &v)
		for range rounds {
			b, _ := json.Marshal(v)
			sum += len(b)
		}
	case "unpack":
		for range rounds {
			r, _ := gzip.NewReader(bytes.NewReader(data))
			b, err := io.ReadAll(r)
			if err != nil {
				panic(err)
			}
			sum += len(b)
		}
	case "pack":
		for range rounds {
			var b bytes.Buffer
			w, _ := gzip.NewWriterLevel(&b, level)
			w.Write(data)
			w.Close()
			sum += b.Len()
		}
	}
	fmt.Println(sum)
}
