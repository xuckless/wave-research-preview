# self: a compiler of Wave in Wave

So far it lexes, parses and formats. Names, types and checks come next, then the C backend. The compiler in Rust stays the
one that people use, and the judge of this one.

## Layout

Each file imports only files above it, but for `statements`, `expressions` and `patterns`, which hold each other.

| File | One concern |
|---|---|
| `span.wave`, `diag.wave` | Places, and what is wrong there |
| `names.wave` | Each name once, as an id |
| `wide.wave` | Whole numbers up to 2^127 - 1 |
| `token.wave`, `unseen.wave`, `literal.wave`, `lex.wave` | Text to tokens |
| `tree.wave` | The tree, in stores. Nothing in it speaks of C but the language name of `extern` |
| `cursor.wave`, `signature.wave`, `statements.wave`, `expressions.wave`, `patterns.wave`, `parse.wave` | Tokens to tree. `parse.outcome` is a tree or all mistakes |
| `pieces.wave`, `fmt.wave` | The one layout |
| `dump.wave` | Tokens and tree in the form that `wave dump` prints too |
| `self.wave` | The commands |

## The judge

```sh
cargo test --test programs -- the_compiler_in_wave
```

It builds `self/` once, under the sanitizers and with `--audit`, and for every `.wave` file of the repository compares what `self dump` and
`wave dump` print: the tokens with their values, the tree with every place, the layout, or the code and place of each
mistake of these passes. Then `self verify` checks on each file what the passes promise each other (`CONTRACTS.md`). By hand:

```sh
cargo run --release -- build --audit self/self.wave -o target/self
target/self dump FILE...      # as `target/release/wave dump FILE...`
target/self fmt FILE          # prints; `wave fmt` writes the file
target/self verify FILE...
```

`verify` only formats each file, in an isolate of its own, and the `audit` clauses of the passes hold them to their word. So it
needs a build with `--audit`: without it there is nothing that checks, and it finds no broken promise. The judge builds it so.

Not compared: the words of a message, its hints and its fixes. Those of `self/` are often shorter, and it has no fixes.
Not done: loading the files that are imported, and the refusal of what a later version holds (`E0001`), which the Rust
compiler decides after parsing.

## How fast

`self bench lex|parse|fmt TIMES FILE...` and `wave dump --bench` with the same words read the files once and run the pass
TIMES times. Milliseconds for one pass, the middle of 9 runs and the least and most, with the two taking turns. The files
are read and the process started once in each run, which is in the number.

| Input | Pass | Rust | self/ | self/ by Rust |
|---|---|---|---|---|
| `src/std/json.wave`, 68 kB | lex | 2.23 (2.18-3.56) | 1.86 (1.80-2.87) | 0.83 |
| | parse | 4.70 (4.57-4.75) | 2.97 (2.91-3.20) | 0.63 |
| | fmt | 6.36 (6.27-6.39) | 4.93 (4.81-4.98) | 0.77 |
| all 2041 files, 2.3 MB | lex | 80.8 (79.1-92.0) | 65.8 (64.2-97.2) | 0.81 |
| | parse | 167 (160-275) | 112 (107-135) | 0.67 |
| | fmt | 206 (203-207) | 185 (182-187) | 0.90 |

On an i7-14700F with 28 threads, shared: the load was 6 to 8, with a busy Python process beside all of it and a Rust build
at the start. Rust is `cargo build --release`, `self/` is `wave build`.

`self/` is not slower, so nothing was profiled. That it is faster is no statement about the languages: the two do not do
the same work. A token of `self/` is its kind and place, while the Rust lexer owns a `String` for each name and copies
every token once more; names in `self/` are interned; and `self/` reads operators by one climbing function where Rust goes
down a function for each level. Which of these counts is not measured.
