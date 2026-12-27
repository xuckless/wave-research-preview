# Ports to Wave

## Licences (read first, on the web, as text)

- chi (go-chi/chi, LICENSE): MIT, Copyright (c) 2015-present Peter Kieltyka, Google Inc. Allows use, change, copying and
  distribution. Asks that the copyright notice and the permission notice go with all copies or substantial portions.
  A port of the REST example is allowed. The notice is in rest/LICENSE.chi.
- go-junit-report (jstemmer/go-junit-report, LICENSE): MIT, Copyright (c) 2012 Joel Stemmer. Same terms.
  The notice is in junit/LICENSE.go-junit-report.

## rest/rest.wave (chi _examples/rest)

Run: `wave build rest/rest.wave -o rest/rest; rest/rest 127.0.0.1:3333`

Same as the original: all routes and their order of precedence, status codes, JSON fields and their order, `omitempty` of
`user`, `elapsed`, lower-cased titles, the thrown-away `id`, IDs 10 to 109, `.json` at the end of a path, the escapes of
`<>&`, and that every `/admin` route answers 403 (nothing in the original ever sets `acl.admin`, so its three admin handlers
cannot be reached; they are not ported).

Left out or different:
- `-routes` (router documentation).
- The request ID middleware (shows nothing to a client). The log line has another form, without address or ID.
- `Recoverer` covers every route; here only `/panic` runs in an isolate. A trap elsewhere ends the server.
- Titles are lower-cased for `a` to `z` only.
- Error texts for a body that is no JSON are those of Wave's `json`, not Go's. A body that is no UTF-8 counts as empty.
- A `PUT` that fails changes nothing (the original may have changed a part of the article).
- The store is behind a mutex (the original has data races).
- Listens on 127.0.0.1:3333 unless told otherwise (original: all addresses). At most 64 connections, 60 s without bytes ends
  one (original: no limits). Bodies over 1 MB and requests that `http.reader` finds ambiguous are refused.
- `Allow` on a 405 and the order of header fields may differ. Not compared with a running original: no Go program was run.
- `http.serve` could not be used (nothing shared and changeable), `nursery[64]` is not built.

Tested: the tests in the file (router, JSON in and out, and the server over the in-memory network, including the limit of
connections and a trap); the built program with curl on 127.0.0.1. The limit of 64 was not exceeded in a real run.

## rest/sqlite/rest.wave

The same service with SQLite as its store: one task owns the connection and is asked over a channel. 634 lines, 499 without blank
and comment lines, against 437 / 349 without tests for `rest/rest_with_serve.wave` and 490 / 397 for `rest/rest.wave`. It has no
tests of its own; the `store` row of `tests/net.py` tests it, where there is SQLite.

## junit/junit.wave (go-junit-report)

Run: `go test -v 2>&1 ./... | junit/junit -set-exit-code > report.xml`

Flags ported: `-no-xml-header -package-name -set-exit-code -version -in -out -iocopy -p -parser gotest|gojson -subtest-mode
-go-version`, one or two dashes, `-h`/`--help`.
Left out: `-debug.print-events`; `-flag=false` for a flag without value.

Different:
- `-version` and `-help` print other words; mistakes in flags have the wording of Wave's `flags`.
- `-p` properties keep the order of the command line; packages without a summary keep the order of the input (Go: random).
- A benchmark that ran several times keeps the log lines of its first run (in the original, of a run that Go's map order
  picks). The averages of `ns/op` and others are not computed, since the XML never shows them.
- The whole input is read before anything is parsed. Characters that XML forbids are replaced also in build errors.
- `-out` writes beside the file and renames; what is no ordinary file is appended to.

Comparison with testdata/ (inputs given on standard input, `-p go.version=1.0`, host name and time replaced):
- Byte for byte equal (19): 001, 009, 010, 011, 013, 016, 019, 021, 023, 025, 027, 032, 034, 100, 101, 103, 105, 111, 112.
- Equal but for white space at the start of lines (5): 008, 018, 026, 036, 037. There the input or the report came to me
  through a web page reader that drops indentation; what differed was only that indentation. 037's report as I received it
  also has empty lines that mine has not; I could not tell whether they are in the file.
- Compared only against a description of the report, no difference seen (5): 012 (11 tests, 4 failures, 1 skipped), 015,
  022 (times 0.000, 0.264, 1.314), 038, 102.
- Not compared: 005, 007, 014, 017, 024, 028, 029, 030, 031, 033, 035, 039, 104, 106-110, 113 (input or report not obtained
  unchanged, or not tried).
The expectations of the tests in the file are my own short inputs, not copies.
Also not compared: the Go program itself was never run; `parser/gotest/internal/reader` I saw only as a summary, so the
handling of lines that are not JSON, and of lines over 64 KiB, follows that summary.

## Counts

| | rest | junit |
|---|---|---|
| Wave, without tests (lines / without blank and comment lines), after `fmt` | 490 / 397 | 1007 / 867 |
| Wave tests (lines) | 140 | 107 |
| Go (lines / without blank and comment lines) | 520 / 312 (main.go) | 1732 / 1265 (ten files, without reader.go, as received) |
| `wave check` until first accepted | 7 | 6 |
| Findings until then, by code | E0103 12, E0101 9, E0002 2, E0301 2, E0001 1, E0102 1, E0110 1, E0201 1, E0212 1, E0402 1, E0502 1 | E0101 14, E0117 5, E0002 2, E0113 1, E0119 1, E0123 1, E0209 1, E0312 1, E0402 1 |
| `wave check` in all (tests added later) | 17 | 10 |
| Later findings | E0613 5, E0002 3, E0402 1 | E0201 1 |
| Lines that only turn JSON or XML into values and back (without blank and comment lines) | about 125 (31 out, 94 in) | about 210 (30 JSON in, 180 XML out) |

Do not read the last row as a third that a derive would save. Most of the 125 lines of the REST service imitate Go: its words for
errors, names of fields in letters of any size, and three states for a field. Reading a type with six fields, a list and an option
among them, takes 19 lines in plain Wave.

Examples. rest, out: `member("user_id", json.from_i64(a.user_id)),`; in: `c.title = try text_field(d, m.value, "title")`.
junit, XML out: `attribute(mut out, "failures", "{n.failures}")`; JSON in:
`unwrapped(pkg: try event_text(d, "Package"), text: try event_text(d, "Output"))`.
The Go originals do this with struct tags and no lines of their own.
