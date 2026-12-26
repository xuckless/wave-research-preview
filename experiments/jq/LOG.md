# What writing `examples/jq.wave` showed

1,279 lines, of which 1,154 are the program and 125 its tests. 18 runs of `check` on the whole file, each kept. Counts are of
reports by the checker, or of places in the code where that is said. The author knew Rust and had read all of `SPEC.md`.

## Holds: every `E0312`

7 reports at 3 places, all in the first draft and none later. That is 0.55 reports, or 0.23 places, per 100 lines.
All three have one cause: `read_name(r: mut reader) -> str from r` returns a word, and `r` is wanted again.

| Place | Reports | What was refused | Textual last use | Last use on each path | A read hold | Way round it |
|---|---|---|---|---|---|---|
| `read_value` | 2 | `match read_name(mut r) { … _ => { r.at = start; fail wrong(r, …) } }` | No, there is no `let` | No, there is no `let` | 1 of 2 | Another shape: `if take_word(mut r, "null")`, three times |
| `read_key` | 1 | `let name = read_name(mut r)`, then `fail wrong(r, …)` in an `if`, then `copy name` | No, `name` is used further down | Yes | Yes | Reorder: the `copy` that was due anyway moved up |
| `read_word` | 4 | `let word = read_name(mut r)`, then `match word` whose arms read on with `mut r`, and whose last arm sets `r.at` and names `word` in its error | No, the last arm uses `word` | 2 of 4, if a `match` on text keeps no hold | 1 of 4 | **A copy**: `let word = copy read_name(mut r)` |
| Total | 7 | | **0** | **3** | **3** | |

The middle columns are worked out by reading. The read hold was built later, see the end.

- *Textual last use*: the hold ends after the last line that names it. *Last use on each path*: it ends where no path from here
  names it, as in Rust since 2018.
- *A read hold*: a plain `fn` that takes `r: mut reader` and returns `str from r` would leave `r` held for reading, not as
  `mut`. The function is over and what it returned can only be read. Today the hold is `mut`, because the parameter is.
- With the last two together, 5 of 7 pass. The other two set `r.at` while a word of `r.src` is held. The fields are apart, but
  `from r` cannot say so.

| Avoided how | Times |
|---|---|
| Extra block | 0 |
| Copy made only for the checker | 1 (`read_word`) |
| Struct split in two | 0. `reader` holds the text and the position, on purpose |
| Reorder | 1 |
| Another shape | 1 |

Shapes chosen in advance to avoid it: 2.

- `read_text` ends with `r.at += 1`, not `take(mut r, '"')`, because `body` still points into `r.src`. Inside one function the
  fields are apart, and a call would hold all of `r`. No last-use rule helps, since `body` is used afterwards.
- `read_number` returns an owned `string`, not a `str from r`.

**Against the test in `SPEC.md`.** The first half is not met: ending at the last use accepts 0 or 3 reports in 1,279 lines, not
more than 1 in 100. The second half is met by its words, since one copy was made only for the checker. But that change would
not have removed the copy: the last arm of `read_word` needs the word after `r` has changed. What would have helped as
much is the read hold, which needs no last use at all. A reader that keeps its text and position in one struct did meet
the rule at once, as the question says, and then met it only where a function *returned* a view of the reader.

## `move fn` and `iter fn`

- **A function that had to fail before calling a `move fn`: 0.** The program has no `move fn`. Every closure is a `mut fn`.
- **An `iter fn` that wanted to wrap another: 1, `answer`, and it could not be one.** The three iterators that remain
  (`values`, `characters`, `elements`) wrap nothing.
  - `answer` was tried as an `iter fn` that loops over itself for `|`, `[]`, `.a` and `select`. **Wrapping and recursion work**,
    in the checker and the interpreter, and one with owned results gave the right answers.
  - What does not work is **lending something the iterator made**. `a + b` makes a value that only the iterator owns, and
    `yield` refuses it with `E0303` (2 places). So one function cannot lend parts of its input for `.a` and a new value for
    `a + b`. Giving everything away owned would copy the whole document for `.`.
  - It became `fn answer(q, v, out: mut fn(json) fails query_err)`, which lends both. This costs one more level of closure for each
    step, and a caller cannot stop early except by failing.
- **Two iterators cannot be stepped together.** `order_text` wants to walk two texts side by side, and copies both into a `vec`
  instead (`codes`). Only texts with an escape pay for it.

## Every other error

Attempts counts the runs of `check` until that report was gone.

| Code | Reports | Attempts | Did the message say what to do? |
|---|---|---|---|
| `E0110`, `E0101`, `E0112`: matching a union of two struct errors | 14 | 1 | No. It says `syntax_err` cannot match a `one_of[…]`. The two could not be told apart at all, so both errors became enums of one variant. The 10 `E0101` and `E0112` only follow from it |
| `E0110`: `box` missing | 4 | 1 | Yes, it gives the fix |
| `E0110`: `0x7f >> size` became an `i64` through its shift | 1 | 1 | Yes |
| `E0212`: owned value used without `move` or `copy` | 15 | 1, and 2 for `args[i]` | Yes, but for `args[i]` it offers a copy, a `with` or `replace`. `let path: str = args[i]` was refused with the same words; see bug 3 |
| `E0116`: `order_of[u32]` as a value | 1 | 1 | Yes: wrap it in a closure |
| `E0502`: `alloc` missing for a message | 1 | 1 | Yes |
| `E0002`: `test` is a keyword and cannot be a pattern | 1 | 1 | Half. It does not say that the word is reserved |
| `E0610`, `E0611`: examples that were wrong | 2 | 1 | Yes. **Both were real bugs**, see below |
| `E0614`: allowed inputs that trap, from plain `check` | 6 | 2 | Yes, with the input. Better than expected |
| `E0614` from `check --fuzz` | 27 at first, 2 left | 3 | Yes. The 2 left are named below |
| `E0611`, `E0613`: a stack overflow in the interpreter | 6 | | Bug 1 |

- **What the examples caught.** `<<` binds tighter than `-`, and `&` as tightly as `>>`, unlike in C. That was wrong in 4 places,
  all in Unicode arithmetic, and four examples of one line each found it before the program ever ran.
- **What the tried inputs caught.** `s[a..b]` traps when an end lies inside a character. `wrong` did that. The same mistake in
  `take_word` was found by reading: it would have made the bad input `nul€` a trap.
- **A type's `invariant` guides the tried inputs**, also in private functions, where it is never checked. One line on `reader`
  removed four `requires` and took the reports of `--fuzz` from 27 to 6.
- `check --mutate` reported 291 survivors, because `test` blocks do not count and most of this program is tested through them.
- The 2 reports of `--fuzz` that are left: `length` of a `text` that breaks the rule for texts, which only a type of its own could
  state, and `expect_all`, a helper for tests that asserts. Nothing marks a function as part of the tests.

## Missing or painful

| What | Workaround | Cost |
|---|---|---|
| **No way to make a character from a number, or a text from bytes** | None. `\u00e9` cannot be turned into `é`, so texts are kept in their escaped form and compared by meaning | The tool prints `"\u00e9"` where `jq` prints `"é"`. Lines: `one_spelling`, `write_code` and `write_hex`, 47 |
| No `parse_f64` | Written by hand, with whole numbers of any length | 114 lines, from `float_of` to `order_whole` |
| `s[a..b]` traps inside a character, and there is no `starts_with` | `bytes(s)[a..b] == bytes(word)` | 1 function, and a trap waiting in every parser |
| `match` takes one value | A `match` inside a `match`, with `_ => 0` for pairs that cannot happen | 8 nested matches in `order` and `combine` |
| No writing of a list with commas between | `if i > 0 { append(mut out, ",") }` | 2 places |
| `drain` takes only an `fn`, so it cannot collect into anything | `swap` and `pop` | `without_doubles` |
| Text in a table must be owned | `copy src` in the tests | 8 copies |
| A list of errors in a union must be enums | One-variant enums | 2 types |

## `derives json`

**0 lines.** The tool reads JSON of any shape, so it has no struct to derive from, and it cannot decide this question. What it
could have used is a JSON *value* in the library: reading (about 65 lines), texts (193) and writing (55). Even that would
have to keep numbers and their digits as written.

## Bugs in the compiler

1. **Contracts were checked inside contracts**, from the second call down, in the interpreter and the C backend. `SPEC.md` says
   they rest. A clause that reached its own function through another ended in a full stack. Fixed in its own commit, with tests in
   `tests/run/contracts.wave` and `tests/run/accessors.wave`.

   ```wave
   fn opposite(b: bool) -> bool needs {}
       ensures is_opposite(result, b)
   { not b }
   fn is_opposite(a: bool, b: bool) -> bool needs {} { a == opposite(b) }
   ```

2. **`bytes(s)` copies the whole text in the interpreter**, so a loop that calls it is quadratic. 260 KB with 20,000 `null`s took
   19 s; the same with numbers took 2.3 s. Compiled code is not affected. Not fixed.

   ```wave
   for i in 0..len(s) { if bytes(s)[i] == 0 { n += 1 } }
   ```

3. **`let b: str = s` is refused for a `string`** with `E0212`, though the third implicit action in `SPEC.md` passes a `string` where
   `str` is expected, and the hold rule names "a converted `string`". Either the checker or the text is wrong. Not fixed.

   ```wave
   fn f(s: string) -> i64 needs {} {
       let b: str = s
       len(b)
   }
   ```

4. **Struct errors in a union cannot be told apart** in `catch e { match e { … } }`. `SPEC.md` allows any type in `fails a | b` and does
   not say how to match it. Not fixed.

## Checks

| Check | Result |
|---|---|
| `compare.py`, against `jq` 1.7.1, compiled, 95 s | 3,566 questions with the same answers and 4,701 that failed after the same answers. No difference outside what the tool leaves out |
| The same run, broken JSON against Python's parser | 2,893 refused by both, 531 still good for both, and no trap |
| The same run, 40 s of it with Clang's address and undefined-behaviour checks | Silent, and no memory left behind |
| `compare.py`, interpreted, 50 s | 188 questions, no difference (an earlier draft) |
| `floats.py`, against Python | 99,987 numbers, half of them close to a tie, and none rounded differently |
| Tests and examples, interpreted and compiled | Pass |

`compare.py` keeps away from two known differences. `jq` turns a number into floating point before it compares, so for `jq`
`9007199254740993 + 0 == 9007199254740993` is true, and here it is false. And past the largest number `jq` keeps
infinity, where this tool stops at the largest.

## Speed

A file of 40 MB from `big.py`: 240,253 records on an Apple M2 Pro. Median of five runs and the most memory used. The machine was
in normal use, at a load of about 5, so trust the ratios more than the numbers.

| Query | This tool | `jq` 1.7.1 | Node 22 |
|---|---|---|---|
| `length` | 0.42 s, 308 MB | 0.61 s, 456 MB | **0.39 s**, 343 MB |
| `.` | **0.50 s**, 348 MB | 1.91 s, 487 MB | 0.58 s, 608 MB |
| `map(select(.score > 50)) \| length` | 0.53 s, 421 MB | 0.72 s, 458 MB | **0.40 s**, 346 MB |
| `.[] \| .place.lat` | 0.46 s, 308 MB | 0.70 s, 464 MB | **0.34 s**, 372 MB |
| `map({id, n: (.tags \| length)})` | 0.56 s, 364 MB | 0.96 s, 573 MB | **0.41 s**, 376 MB |

- These numbers decide nothing. Node's parser is hand-tuned native code inside V8, and this tool is plain Wave. The test that
  counts sets a Wave kernel against the same algorithm in plain C: `experiments/backend/run.py`.
- Node wins four of five. It ran the same work as a script of one line, with `JSON.parse`, which does not keep digits.
- `.` flatters this tool. It prints numbers and texts as they came, while `jq` decodes and formats each one.
- `jaq` and `gojq`, which are faster than `jq`, are not on the machine. No comparison with them was made.
- Interpreted, 1 MB takes 81 s, mostly because of bug 2.

```sh
python3 experiments/jq/big.py 40 > /tmp/big.json
wave build examples/jq.wave -o /tmp/jq-wave
python3 experiments/jq/time.py /tmp/jq-wave /tmp/big.json
python3 experiments/jq/compare.py 60 1 /tmp/jq-wave       # seconds, seed
python3 experiments/jq/floats.py /tmp/jq-wave
```

## After `await` came to file io

`SPEC.md` writes a call to a passed function for the worst case, `try await f(x)`, and a recursive one needs `await box`. The
tool was written before the checker knew that. It then reported 43 places here, one after the other: 36 `E0701`, 6 `E0703` and
1 `E0502`. All 43 went away with the change the compiler itself offered. `main` was left, since more authority is a person's
decision.

None of those callbacks ever pauses, so the marks say nothing. The type can say it too, by listing its effects without
`suspend`, and the tool does that: 12 lines changed and no `await` outside file io. The price is that `answer` and five others
now declared `io.term`, though only their caller prints. There was no way to say "whatever `f` needs, but it does not pause".

## After the library gained text functions

`parse_f64`, `starts_with`, `string.from_code` and `string.from_bytes` came from the table above. With them the tool prints
`"\u00e9"` as `"é"`, as `jq` does, and is about 100 lines shorter, since its own arithmetic for rounding went.
`starts_with` did not replace `has_word`: that one may be asked about a place inside a character, where a slice of text traps.

## After the two rules changed

- **A read-only result holds its source for reading only.** `proofs/Roots.lean` and `experiments/roots_fuzz.py` had it so from the
  start; the checker was stricter than both. `word_ok`, `read_beside_result` and `no_write_beside_result` now state the case.
  The copy in `read_word` stays, since its arms change `r` while the word is used.
- **What is passed in does not pause, unless `needs` says `await f`.** The five callbacks here say only `needs { out }`,
  `needs { print }` or `needs { each }` again. No function but `main` claims `io.term`, and no `await` is left outside file io.

## After the library gained JSON

The tool reads and writes with `import json`, and keeps for itself what is about queries. Without comments, empty lines and
tests it went from 896 lines to 634. The sections for reading JSON, texts and writing are gone but for what queries need.
Comparing numbers by their digits stayed, since only this tool wants it.

Processor cycles, in millions, on a file of 20 MB from `big.py`, the middle of three runs on an Apple M2 Pro that was busy
(a load of about 30). The output is the same to the byte, and so is the most memory, within 1%.

| Query | Before | With `json` |
|---|---|---|
| `length` | 504 | 428 |
| `.` | 594 | 561 |
| `map(select(.score > 50)) \| length` | 611 | 532 |
| `.[] \| .place.lat` | 566 | 487 |
| `map({id, n: (.tags \| length)})` | 643 | 553 |

- It is faster although texts lose their escapes now and get them again: names and texts are compared as they are.
- **Half of a surrogate pair is refused**, where the tool printed U+FFFD as `jq` does. `compare.py` counts such a text as no JSON.
- What is nested 1,001 deep is refused, and before it was 1,002.
