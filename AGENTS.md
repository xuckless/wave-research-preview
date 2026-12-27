# AGENTS.md

Wave (working name) is a programming language for agents to write and people to review.
`SPEC.md` is the source of truth. When code and spec disagree, stop and say so; never bend one quietly.

## Map

| Path | What |
|---|---|
| `SPEC.md` | The language |
| `src/` | The checker and interpreter, in Rust, no dependencies |
| `src/std.wave`, `src/std/` | The library: signatures of what the compiler has rows for, and one file for each module that is written in Wave. Try one with `check src/std/heap.wave`; other programs see a change after `cargo build` |
| `src/emit.rs`, `src/emit/`, `src/runtime.h`, `src/alloc.h` | The C backend. What `wave run` does is what it must do |
| `src/tasks.h` | What compiled tasks stand on: turns, nurseries, channels, how a task pauses. Only programs with tasks hold it. `tests/c/tasks.py` tests it alone |
| `src/mutex.h` | The word of a `mutex` in compiled programs, and how several are taken in one order. `tests/par.py` tests it, with mistakes put in |
| `src/net.h`, `src/interp/loopback.rs` | Operations of `net`, and the network in memory that tests have, compiled and interpreted |
| `src/io.h`, `src/driver.rs` | Real sockets, and calls that block on helper threads, for programs whose tasks use `net`, `fs` or C that waits. Both stand on `vendor/libratev`, which is never changed here |
| `src/interp/os_unix.rs`, `src/interp/os_windows.rs` | All that the interpreter asks of the system beyond Rust's library: waiting, pipes, signals, children, files |
| `src/system.rs`, `src/paths.rs`, `src/entropy.rs` | What is refused on Windows, by name; paths with `/` everywhere; random bytes of the system. `.github/workflows/windows.yml` names the tests that run there |
| `src/isolate.h`, `src/away.h`, `src/stay.h` | How a program goes into an isolate and out again; `await isolate.run` on helper threads; work of an isolate that waits. The memory of one is in `src/alloc.h` |
| `src/across.h` | `await par for` on several threads. `tests/c/across.py` holds a model of it |
| `src/proc.h`, `src/interp/proc.rs` | Children of `proc`, compiled and interpreted |
| `src/embed.rs` | The files that constants hold: `embed.text` and `embed.bytes` |
| `src/par.h`, `src/check/par.rs`, `src/interp/par.rs`, `src/emit/par.rs` | `par for`: how threads share out its items, what a body may not do, and how its items take turns in the interpreter. `tests/par.py` tests it |
| `src/emit/pieces.rs`, `src/cache.rs`, `src/record.rs` | Cuts the C of a long program into pieces, and keeps their object files; whether the C of a package is still what its object was made of |
| `src/crew.rs` | Examples, tests and made-up inputs on several cores, with everything they say in order |
| `src/export.rs`, `src/emit/export.rs`, `src/library.h`, `src/library.rs` | `pub extern fn` and `build --lib`: which signatures C can call, and the header; the functions that C sees; what a library's runtime has in the place of a start; and how both libraries are linked. `tests/lib.py` tests it |
| `src/callback.rs`, `src/emit/callback.rs`, `src/hook.h` | `extern fn` without `pub`, and `hook`: what C may give and take, the functions that C sees, and the slots with their numbers, by the steps of `proofs/Hook.lean`. `tests/c/hooks.py` tests it. `src/stack.h` finds the end of a stack that C chose |
| `src/crash.h`, `src/marks.h` | What a program says when a signal ends it, and by which marks and sections it tells C from Wave. `tests/c/crash.py` tests it, and `tests/c/tells.py` for libraries below C, Python, Rust and Go |
| `src/settings.rs`, `src/package.rs`, `src/project.rs`, `src/ceiling.rs`, `src/new.rs` | `wave.toml`; what a package says of itself; which packages a program is made of; what each may do and show; `wave new` |
| `src/promise.rs`, `src/update.rs`, `src/publish.rs` | What a package promises and how two versions differ; `wave update NAME` and `outdated`; `accept` and `publish` |
| `src/deps.rs`, `src/store.rs`, `src/git.rs`, `src/content.rs`, `src/sha256.rs`, `src/place.rs` | Which versions, and the commands that change them; `wave.lock` and where the content lies; the only file that runs `git`; what a package may hold and its hash; the folder of the user |
| `src/reach.rs` | Which functions get to C that a package answers for |
| `tests/` | `run/` must pass, `tasks/` must pass too, and those with a `main` do the same compiled, `reject/` must fail with the code named in its first line, `unbuilt/` is correct but not compiled yet, `ask/` is what `context` and `facts` are asked about; `c/` is linked with real C; `settings/` holds one `wave.toml` each, and `lib/` the C that they name; `headers/` is compared with `real.h`; `packages/` holds packages, whose `wave.toml` names the code in its first line: `cases/` are checked, `built/` have C, each of `settings/` stands alone among those of `around/`, and `jq/` is the JSON tool as a package and a program; `net/` is run by `tests/net.py` against real sockets and a driver that answers at random; `lib/` are libraries and their callers in C and Rust, for `tests/lib.py`, and `lib/refused/` those that are not built. A program of several files is a folder, and its root has the folder's name: `run/modules/modules.wave`; `tls/` is the package `tls` beside `openssl`, `https/` the package `https` beside Go, `websockets/` the module `websocket` beside node and bun |
| `packages/` | Packages around C that are no part of the library. The C is never changed here: `ORIGIN` in each says where it is from, and `packages/fetch.py` compares it and takes a newer release. `packages/tls.py` says which files of its two libraries `tls` needs, and writes what goes around them. `tests/brotli/brotli.py` tests `brotli` |
| `examples/` | Programs written from the spec |
| `self/` | A compiler of Wave in Wave. `self/README.md` says how far it is, and what is next. `src/dump.rs`, `src/collected.rs` and `src/typed.rs` print the same as `dump.wave`, `namedump.wave` and `typedump.wave` there, and a test in `tests/programs.rs` compares them. So a new rule of the checker may need its counterpart there. `self/tables.wave` is written by `wave dump --tables`: change the tables in `src/` |
| `tools/parse.py` | Second parser for the same grammar. Both must agree |
| `tools/holes.py` | Random programs that borrow, move and exit. An internal error is a hole in the checker. One in three is read again with its declarations in another order, which must change nothing. `tools/tasks.py` is its part for nurseries, with a model that plays them through |
| `tools/tasks.py`, `tools/turns.py` | Programs with tasks for `holes.py` and `fuzz.py`: one plays through every order, the other knows what each seed must print |
| `tools/paths.py` | Functions that lend by a path of fields, for `holes.py`, and callers that change the value by other paths |
| `tools/patterns.py` | Programs for `holes.py` that change what was matched in the arm, and check what the names of the pattern say, interpreted and compiled |
| `tools/views.py` | Programs for `holes.py` that put views into lists, caught values and written types, then change what was viewed |
| `tools/frames.py` | Programs for `fuzz.py` that give functions that wait to each other. A checked build stops when a frame comes from the heap and no signature says `alloc` |
| `tools/loops.py` | Loops for `fuzz.py` at both ends of each width of number, and `while` loops with steps as large as fit |
| `tools/exports.py` | Random exports, and C that calls them, from two threads and wrongly. `mistakes` plants errors |
| `tools/choices.py` | Hides a function that does what it may not in choices inside of choices, beside a harmless twin that must be accepted |
| `tools/cores.py` | Programs with `par for` and atomics for `fuzz.py` and `tests/par.py`, and a model that knows what they print |
| `tools/fuzz.py` | Runs random programs interpreted and compiled, and compares |
| `tools/strangers.py` | Gives broken bytes to every module that reads what a stranger sends. Nothing may trap |
| `tools/signs.py` | Programs for `holes.py` that hand functions on in many ways, and some try to hide an effect, a failure or a pause. What each run does is compared with the signatures |
| `tools/roots.py`, `tools/roots.lean` | Random programs that lend, build views of views and change what they hold, judged by `proofs/Roots.lean` and by the checker. What the rules refuse the checker must refuse. `mistakes` puts mistakes into `src/flow.rs` that it must find. Needs Lean |
| `tools/core.py`, `tools/judge.lean` | Random programs that are nearly right, judged by the rules proved in `proofs/Signs.lean` and by the checker. A difference that no row in it explains is a finding. Needs Lean, so `cargo test` does not run it |
| `tools/mangle.py` | Damages our programs and gives them to every command. None may crash. Every second one is changed so that it may still run, and then does the same interpreted and compiled |
| `tools/cache.py`, `.cargo/config.toml` | Keep what is built here out of the user's cache. A script that runs `wave build` imports the first |
| `proofs/` | Lean proofs of the core rules |
| `experiments/`, `EVIDENCE.md` | Measurements behind the design. `agent/GUIDE.md` is what an agent reads that writes Wave, and tests hold it to the library. `attack/TRIED.md` lists what was tried against the compiler: read it before you try more, and add to it. `stays-up/` runs servers for days |

## Commands

```sh
cargo test                          # everything
cargo run -- check FILE             # check, then run its examples and tests
cargo run -- check                   # the whole package around this folder, with its examples
cargo run -- add ADDRESS            # shows a package from git; the owner accepts it. `remove`, `update`, `outdated` and `vendor` too
cargo run -- publish                # checks what others would get, and tags its version; `accept` writes `spec.lock`
cargo run -- run FILE [ARGS]        # check, then run main; without FILE that of the package
cargo run -- new NAME [--lib]       # a new package; `--from FOLDER` begins with an example of one
cargo run -- run --seed N FILE      # tasks on simulated time, in the order that N gives; `check --seed N` does so in tests, and WAVE_SEED=N in a program built with `--sanitize`
cargo run -- check --json FILE      # one record per finding; --fix applies the mechanical fixes
cargo run -- explain CODE           # the rule, a refused program and an accepted one
cargo run -- fmt FILE               # the one layout
cargo run -- edit FILE              # definition edits, as JSON on stdin
cargo run -- context FILE DEF       # what to know before changing DEF, such as `calc.eval`; --budget TOKENS, or 4000
cargo run -- facts FILE DEF         # how it may trap, checks left, stack, loops, and through whom it uses each effect
cargo run -- build FILE [-o OUT]    # check, then compile; OUT ending in .c keeps the C
cargo run -- ci                     # in a package: all that a build server looks at; changes no file of it
cargo run -- build --lib FILE [-o NAME] # libNAME.a, the shared library and NAME.h, from every `pub extern fn`
cargo run -- cache [clean]           # what is kept of earlier builds, or away with it
python3 tools/parse.py SPEC.md examples/*.wave
python3 tests/net.py sanitized       # sockets, files and C that waits, under the sanitizers; `mistakes` plants errors
python3 tests/par.py                 # loops on every core under the thread sanitizer and the others, about a minute; `mistakes` plants errors
python3 tests/lib.py                 # libraries called from C, C++ and Rust, linked both ways and under the sanitizers, under a minute; `mistakes` plants errors
python3 tests/c/tasks.py all         # random tasks on `src/tasks.h`, under each sanitizer and with mistakes put in
python3 tests/c/across.py            # a model of what tasks on two threads do to each other, in every order, and with mistakes put in
python3 tests/c/tells.py              # libraries that crash or trap below C, Python, Rust and Go; says which language is not there
python3 tests/http/attacks.py        # attacks examples/server.wave over real sockets, under the sanitizers
python3 tests/http/core.py           # the module `http` beside Go's net/http, and how much memory a stranger can take
python3 tools/core.py 10             # the proved rules against the checker; needs Lean, as `lean` or in LEAN, and says if it is not there
python3 tools/roots.py 60            # the same for roots, after `cargo build`; `mistakes 30` plants errors in the checker
python3 tools/fuzz.py 10             # random programs, after `cargo build`
python3 tools/holes.py 10            # so do `choices` and `mangle`, each for SECONDS and from SEED
```

## Scope

`SPEC.md`, section "Roadmap", decides which version holds a feature. One of a later version is reported as
`E0001 not in 0.3`, never half-built.

## Code style

[caveman-code](https://github.com/xuckless/caveman-code). In order; the earlier rule wins:

1. **Declarative.** Behaviour is data: operators, effects, built-ins and error codes are table rows read by a small engine. Add a row, not a branch.
2. **Explicit state.** One value with named transitions. Never two booleans for one thing's mode.
3. **Simplest code** that keeps 1 and 2. Flat beats nested. Comments say why, never what.

- The spec is the floor. Simplicity cuts how, never what.
- Search before writing. No duplication, no helper with one caller, no option nobody asked for.
- Matches on our own enums are exhaustive: no `_ =>` that would hide a new variant.

## Tests

- A test is a `.wave` file or a table row. No throwaway tests.
- Every rule has one program it accepts and one it rejects.
- Never lock in a bug. If an expectation looks odd, fix the code.
- Say plainly what is proved, what is tested and what is neither.
- No test passes or fails by how fast something was. A time limit only guards against hanging, and is generous.
- A generator is judged by planted mistakes of its kind, at the edges of what it is for, and not by whether it ever found anything. In the tests it runs for a few seconds.

## Commits

- **No AI attribution** in commits, PRs, issues, releases or any message, and no session links anywhere.
- Commit locally, one concern per commit, imperative subject. **Pushing, publishing and releasing wait for the owner.**
- Commit as `xuckless <xuckless@users.noreply.github.com>`.
