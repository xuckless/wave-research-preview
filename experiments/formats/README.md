# JSON and gzip beside others

What `json` and `deflate` do, measured against what people use for it elsewhere.

```sh
cargo build --release
experiments/formats/build.sh FOLDER            # an empty folder outside of the repository; about 250 MB
python3 experiments/formats/run.py FOLDER      # half an hour at most; or some of: values pieces write unpack pack
```

Nothing is fetched. The crates have to be in cargo's store, and `libyyjson`, `libdeflate` and `zlib` in the system.
Whoever is not there is left out.

## What is measured

| Kind | What each round does |
|---|---|
| `values` | From bytes to values of any shape, UTF-8 looked at, and freed again |
| `pieces` | The same text without values. `serde_json` gives no pieces to anybody here, so it is an upper end and no equal |
| `write` | From values to text |
| `unpack`, `pack` | A whole gzip at once, with its checksum. The last column has the size |

A program has its file in memory and does some rounds. What counts is the time of the processor in all its threads, so a
garbage collector is in it, less that of the same program with no round. The figure is the median of five runs, one program
after the other in turns, on one processor. The memory is what the first round takes more than none.

`files.py` makes the files from the seed 20261226: many numbers, many short texts, long texts with escapes, a hundred lists
and objects in each other, an answer like that of a web service, and one of 1 KB. `text` and `program` are this repository
and `wave` itself, so these two change.

## What differs

- **Digits.** Our numbers keep the digits they were written with, and others make an `f64` or an `i64` of them. `yyjson` and
  `serde_json` can keep them too, and have a row of their own for that.
- **Names that come twice** are refused by ours, which looks at each one for that. It takes 13% for many short texts, 7% for
  the 1 KB, 4% for the answer of a web service, and nothing for the others.
- **Vector instructions by hand** are in `libdeflate`, `zlib-ng` and `zlib-rs`, in the checksum that `flate2` puts beside
  `miniz_oxide`, and in that of Go. `yyjson` has none, nor has ours.
- **The zlib of a system** may be another one. On the machine below it is `zlib-ng` 2.3.3, which is much faster than the old one.
- `yyjson`, `libdeflate` and `zlib` are as the system ships them. All else is built for x86-64-v3, as `wave build` does.

## 2026-12-26

`formats.out` has all of it: Linux, i7-14700F, one of its fast cores, `main` at 91dfa13, yyjson 0.12.0, libdeflate 1.27,
serde_json 1.0.157, miniz_oxide 0.9.1, zlib-rs 0.6.10, Go 1.26.12, node 22.23, bun 1.3.14, Python 3.14. MB a second:

| | ours | serde_json | yyjson | Go | node | bun | Python |
|---|---|---|---|---|---|---|---|
| values, numbers | 208 | 265 | 980 | 77 | 143 | 275 | 131 |
| values, short texts | 169 | 117 | 1210 | 97 | 31 | 98 | 96 |
| values, long texts | 387 | 789 | 1039 | 233 | 277 | 422 | 283 |
| values, deep | 58 | 39 | 1210 | 24 | 57 | 121 | 37 |
| values, a web service | 209 | 185 | 968 | 87 | 152 | 387 | 129 |
| values, 1 KB | 356 | 339 | 2856 | 114 | 325 | 458 | 177 |
| written, a web service | 829 | 862 | 2204 | 77 | 257 | 671 | 139 |

| | ours | miniz_oxide | Go | zlib-ng | zlib-rs | libdeflate |
|---|---|---|---|---|---|---|
| unpack text | 615 | 576 | 303 | 1015 | 930 | 1862 |
| unpack JSON | 814 | 816 | 443 | 1722 | 1212 | 3461 |
| unpack what could not be packed | 1995 | 11806 | 5280 | 18333 | 11248 | 21654 |
| pack text, level 6 | 59 | 42 | 49 | 78 | 99 | 157 |
| pack JSON, level 6 | 67 | 42 | 43 | 76 | 73 | 205 |

## What the checks cost

`unchecked.py` empties every place in the C that only traps. The same C with and without them, in the time of the processor:
1 to 8% for values, 19 and 23% for pieces, 14 and 15% for unpacking, 24% for packing text, and 8% for writing short texts. So
it is the shape of the values that is slow, a block for each list and each text, and not the checks.
