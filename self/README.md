# self: a compiler of Wave in Wave

So far it lexes, parses, formats, loads a program of several files, collects its names, types and signatures, and checks
bodies, with generic calls, methods, closures, function values, contracts and invariants, nurseries, channels, `par for`,
isolates and the files that constants hold, checks ownership and flow, and computes constants. The C backend comes next. The
compiler in Rust stays the one that people use, and the judge of this one.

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
| `tables.wave` | What the language knows: built-in types, effects, bounds, modules. Written by `wave dump --tables` |
| `kinds.wave`, `program.wave`, `world.wave` | Types by id; the loaded files; what was collected, and where a name leads |
| `load.wave` | A file and all that its imports reach, with `std.wave` and `std/` read from `src/` |
| `convert.wave`, `facts.wave` | Written types to types; class, bounds, sharing |
| `declare.wave`, `sigs.wave`, `impls.wave`, `collect.wave` | Types, signatures, impls, and the order of it all |
| `namedump.wave` | What was collected, in the form that `wave dump --names` prints too |
| `hir.wave`, `context.wave` | The typed tree, and what the check of a body knows at each point |
| `check.wave` | One definition after the other |
| `bodies.wave`, `loops.wave` | Blocks and statements, and `for` |
| `infer.wave`, `literals.wave`, `operators.wave`, `forms.wave` | Expressions |
| `fit.wave` | Whether a type fits, and how a value is taken or changed |
| `calls.wave`, `namespaces.wave`, `constructors.wave`, `through.wave`, `lookup.wave` | Which function a call means, and its arguments |
| `solving.wave`, `requirements.wave` | Type parameters, their bounds, and what a call does through one |
| `doing.wave`, `closures.wave`, `handed.wave` | What a function that is held or handed on does, and what a call does through it |
| `clauses.wave` | Contracts and invariants |
| `nurseries.wave`, `cores.wave`, `isolates.wave` | Nurseries and `spawn`, `par for`, and `isolate.run` |
| `fits.wave` | What a `lock` block, an item of a `par for` and the work of an isolate may do, as one table |
| `embedded.wave` | The files that constants hold, read when a program is loaded |
| `walk.wave` | What lies directly inside each part of the typed tree |
| `place.wave`, `walker.wave` | A place, what refers to it and what holds it; the state of the walk of ownership |
| `owning.wave`, `leaving.wave`, `flow.wave` | What each expression does with its parts; the ways out of a scope and where paths meet; the pass |
| `verdict.wave` | What `self check` says of a program |
| `eval.wave`, `places.wave`, `running.wave` | Computes constants by walking the typed tree; one way in, `eval.compute` |
| `value.wave`, `arithmetic.wave`, `floats.wave` | What a constant can be, and the operators with what traps in them |
| `sizes.wave`, `growth.wave` | The limits on the size of types and on copies of generic functions, said of a program as a whole |
| `matches.wave`, `coverage.wave` | `match`, and whether its arms cover every case |
| `typedump.wave` | The typed tree, in the form that `wave dump --typed` prints too |

The files from `tables.wave` on import each other as they need. All run from the root of the repository, since `src/` is
looked for there.

## How the data is laid out

- A `program` (`program.wave`) is `std.wave` and the parts that were loaded, each with its own tree. A place is a part and a
  span in it, and part -1 is `std.wave`. Nothing behind the loader changes it.
- A `world` (`world.wave`) is what is known of the program. Names are full names as text, as in the Rust compiler. Types,
  signatures, constants, interfaces and impls are found by them.
- A type is a `ty_id` into `world.kinds`, and each type is there once, so two types are the same where their ids are. Only a
  function type needs `kinds.same`, which does not ask in what order effects stand. Signatures are in a store too.
- The typed tree (`hir.wave`) is that of `src/hir.rs`: each definition has stores of its own for expressions and blocks, and
  every expression carries a `ty_id`. Implicit steps are written out in it. It takes `collect.resolved` for granted. 2c
  walks this tree and changes neither.
- A definition that needs something that is not checked yet is marked with the reason (`context.missing`), and nothing is
  said of it.

## The judge

```sh
cargo test --test programs -- the_compiler_in_wave
```

It builds `self/` with `--audit`, and for every `.wave` file of the repository compares what `self dump` and
`wave dump` print: the tokens with their values, the tree with every place, the layout, or the code and place of each
mistake of these passes. Then `self names` and `wave dump --names`: the types with their fields, kinds and derived things,
signatures, constants, impls and where each name leads, or the stage that refused (`parse`, `scope`, `imports`,
`declarations`) with the code and place of each mistake. What this compiler refuses later, or for C (`E08..`), its dump
marks and the test leaves aside. The files that differ are rows of `NOT_YET` in the test, each a folder and a reason, and a row
that no file needs any more fails it: programs that use dependencies of a package, and mistakes in a `wave.toml`. Then `self typed` and `wave dump --typed`, definition by definition: the whole typed tree, with every type, local and
place, or the codes and places of the mistakes. What `self/` does not check yet has a reason, and each reason a row of
`UNBUILT`, with the folders where it must not come up. `WHOLE` names the folders whose files the Rust compiler refuses
only when it looks at the program as a whole.
The test prints its counts where `--nocapture` is given. On 2026-12-27, 9,455 definitions were checked and agreed, and
808 were not checked, since they need C. The values of 14 more are not computed: a number of a C type 12, a library
function 2.

Then `self verify` checks on each file what the passes promise each other (`CONTRACTS.md`).
At the end `self/` is built once more, under the sanitizers, and run over `self/self.wave`, which takes in all of `self/`,
and every fourth file of `tests/reject` by name. So a mistake in memory that only another file would reach, and that
changes nothing that is printed, goes unnoticed. The whole test takes about a minute on an idle machine. By hand:

```sh
cargo run --release -- build --audit self/self.wave -o target/self
target/self dump FILE...      # as `target/release/wave dump FILE...`
target/self names FILE...     # as `wave dump --names FILE...`
target/self typed FILE...     # as `wave dump --typed FILE...`
target/self fmt FILE          # prints; `wave fmt` writes the file
target/self verify FILE...
```

`verify` only formats each file, in an isolate of its own, and the `audit` clauses of the passes hold them to their word. So it
needs a build with `--audit`, and in any other it says that nothing is checked, and fails. The judge builds it so.

Not compared: the words of a message, its hints and its fixes. Those of `self/` are often shorter, and it has no fixes.
`tools/roots.py SECONDS SEED --check "PATH/self check"` has `proofs/Roots.lean` judge the check of ownership here, as it
judges the Rust one. In a run of 45 seconds on 2026-12-27, from seed 20261227, no difference between
them was left without a rule that explains it, in 1,253 programs.

Not done: dependencies of packages, `wave.toml` itself, everything about C, and the remarks except `unsaid`.

## Where step 2c stands

Part 1, the typed tree without C, is done. Part 2, ownership and flow, says its rules and is not finished.

**The design.** `flow.wave` walks each definition that `check.wave` lowered, once for the body and once for each clause
and example, and changes no tree. `place.wave` has places, roots and holds; `walker.wave` the state (one `option` of what
has happened, none where a point is not reached) and what touches one place; `owning.wave` one row for each kind of
expression and statement; `leaving.wave` every way out of a scope, with its deferred statements, and where paths meet. The
tree is lent beside the `mut` walker. Rules about views go by the type of a value, and a view that holds nothing and could
is said as `traced`, an internal error, in every build. The findings, and what each arm drops, are kept on each definition
and printed by `self typed` as `flow` and `drops` lines, which the judge compares with `wave dump --typed`.

**Said:** `E0206`, `E0207`, `E0208`, `E0214`, `E0303`, `E0304`, `E0306`, `E0307`, `E0312`, `E0402`, `E0403`, `E0405`,
`E0407`, `E0408`, `E0605`, `E0606`, `E0704`, `E0708`, `E0710` and the remark `unsaid`. **Not said:** that a call of C which
waits holds a linear `cptr` as if it changed it (`held_by_c` in `src/flow.rs`), since nothing of C is checked here yet.
Findings have no words, hints or fixes.

**Holes closed.** Every row of `SPEC.md`, "Holes closed since 0.2 was published", that flow decides had a program in
`tests/reject` already, so none was added. The judge compares all of them but those that need C (`c_held_*.wave`,
`c_option_held.wave`).

**Left to do.**

- Agreement with Lean over 5,000 programs:
  `tools/roots.py 230 1 --check "PATH/self check"`. It waited its turn and never began.
- `place_of`, `exact`, `operands` in `owning.wave` and `fields_of`, `has_element`, `unsaid` in `flow.wave` match kinds with
  `_`, which `AGENTS.md` does not allow. One exhaustive function in `place.wave` that says how an expression reaches a place
  would serve them all.
- No mistake has been planted in this pass to see that the judge or Lean finds it.
- One number for the limits of constants: nothing new was found beyond `FOUND.md`, "Constants: where the two count
  differently". `SPEC.md` gives the calls and the memory, and no count of steps or of nesting. No proposal has been made.
- The times under "How fast" were not measured again.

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

`names` loads a program from the disk with all that it imports and collects it, against the same in Rust. 100 rounds in each
run, milliseconds for one round, the middle of 9 runs and the least and most:

| Input | Rust | self/ | self/ by Rust |
|---|---|---|---|
| `src/std/json.wave` | 8.85 (8.75-9.01) | 6.03 (5.98-6.18) | 0.68 |
| `examples/jq.wave` | 19.2 (14.2-336) | 16.3 (9.7-246) | 0.85 |
| `examples/server.wave` | 10.6 (10.3-15.6) | 7.4 (7.2-9.4) | 0.69 |
| `examples/pages/pages.wave` | 19.5 (18.6-39.8) | 13.3 (12.5-23.5) | 0.68 |
| `self/self.wave` | 22.1 (21.8-22.3) | 15.0 (14.7-15.3) | 0.68 |

The same machine, with a load of 7 to 27, which the spread of `jq` shows. Rust also checks what stands between Wave and C,
and `self/` does not, so the two again do not do quite the same work.

`typed` does what `names` does and then checks the bodies, so the difference of the two is the time of that part. Built
without `--audit`, 100 rounds in each run, the middle of 9 runs with all four taking turns, milliseconds for one round:

| Input | Rust `names` | Rust `typed` | self/ `names` | self/ `typed` | The bodies, self/ by Rust |
|---|---|---|---|---|---|
| `src/std/json.wave` | 7.19 (7.17-7.24) | 18.32 (18.16-18.90) | 5.16 (5.13-5.19) | 8.53 (8.50-8.61) | 0.30 |
| `examples/jq.wave` | 11.57 (11.51-11.65) | 32.00 (31.88-32.37) | 8.23 (8.20-8.28) | 14.34 (14.29-14.45) | 0.30 |
| `examples/server.wave` | 11.08 (11.02-23.85) | 29.35 (29.00-34.24) | 7.92 (7.84-9.66) | 13.71 (13.65-21.64) | 0.32 |
| `examples/pages/pages.wave` | 17.21 (17.06-18.31) | 48.13 (47.84-75.56) | 11.97 (11.92-12.67) | 21.24 (21.19-21.79) | 0.30 |
| `self/self.wave` | 40.48 (38.43-46.16) | 141.16 (132.67-167.46) | 30.44 (26.04-32.16) | 62.57 (53.88-65.18) | 0.32 |

The load was 4 to 10. Again the two do not do the same work: Rust also looks at each program as a whole, and `self/` does
not check all of every body.

`self/` is not slower, so nothing was profiled. That it is faster is no statement about the languages: the two do not do
the same work. A token of `self/` is its kind and place, while the Rust lexer owns a `String` for each name and copies
every token once more; names in `self/` are interned; and `self/` reads operators by one climbing function where Rust goes
down a function for each level. Which of these counts is not measured.

With constants computed, `typed` on 2026-12-27, release builds, the middle of 9 runs with the two taking turns, seconds
for one run of the process: `self/self.wave` 0.16 here and 0.36 in Rust, every `.wave` file of the repository at once 6.2
and 14.2. The Rust dump also checks ownership before it computes, so the two do not do quite the same.
