// The lines of `said.wave`, by the package that they are to look like.
package main

import (
	"bufio"
	"context"
	"encoding/json"
	"log/slog"
	"os"
	"time"
)

type pair struct {
	Kind, Name string
	Value      json.RawMessage
}
type asked struct {
	Form, Level, Message string
	Millis               int64
	Always, Fields       []pair
}

func must(err error) {
	if err != nil {
		panic(err)
	}
}

func read[T any](v json.RawMessage) (x T) {
	must(json.Unmarshal(v, &x))
	return
}

func attrs(pairs []pair) (out []slog.Attr) {
	for _, p := range pairs {
		switch p.Kind {
		case "text":
			out = append(out, slog.String(p.Name, read[string](p.Value)))
		case "number":
			out = append(out, slog.Int64(p.Name, read[int64](p.Value)))
		case "fraction":
			out = append(out, slog.Float64(p.Name, read[float64](p.Value)))
		default:
			out = append(out, slog.Bool(p.Name, read[bool](p.Value)))
		}
	}
	return
}

func main() {
	file, err := os.Open(os.Args[1])
	must(err)
	out := bufio.NewWriter(os.Stdout)
	defer out.Flush()
	all := json.NewDecoder(bufio.NewReader(file))
	for all.More() {
		var a asked
		must(all.Decode(&a))
		options := &slog.HandlerOptions{Level: slog.LevelDebug}
		var h slog.Handler = slog.NewTextHandler(out, options)
		if a.Form == "json" {
			h = slog.NewJSONHandler(out, options)
		}
		var level slog.Level
		must(level.UnmarshalText([]byte(a.Level)))
		r := slog.NewRecord(time.UnixMilli(a.Millis).UTC(), level, a.Message, 0)
		r.AddAttrs(attrs(a.Fields)...)
		must(h.WithAttrs(attrs(a.Always)).Handle(context.Background(), r))
	}
}
