# Wave: research preview

Wave is a systems programming language designed for coding agents to write and for people to review.

The idea: **a function's signature tells you everything you may rely on.** What it reads, changes and consumes, how it can
fail, and what it may do to the outside world. The compiler checks each function against its own signature, so
rewriting a body does not break the type, borrow or effect checks of its callers.

```wave
fn withdraw(a: mut account, amount: i64) fails pay_err needs {} {
    if amount <= 0 { fail bad_amount }
    if amount > a.cents { fail too_poor(a.cents) }
    a.cents -= amount
}
```

`mut` says it changes the account, `fails` says how it can fail, and `needs {}` says it touches nothing else: no files, no
network, no clock.

- **Memory safe, with no garbage collector and no lifetimes.** References are never stored, so there is nothing to annotate.
- **No hidden state or authority.** There are no global variables, and every effect is in the signature.
- **Contracts and examples are part of the code**, and are checked with it.
- **It compiles to C**, through Clang.

## Where it is

This is an early experiment, not something to build on. The checker, the interpreter and the C backend cover the language up
to version 0.3: everything that runs on one thread, tasks that wait for each other, for files, for the network and for other
programs, and loops that use every core. Of 0.4 it has programs of several files, and libraries that C can call. It is tried
on macOS with Apple Silicon and on Linux with x86-64. Programs can use C libraries, as
[`examples/sqlite`](examples/sqlite) does without a line of C, and C, C++ and Rust can use libraries written in Wave. Packages
are fetched from git, and nobody has used them for long. The network has no encryption. The syntax will
change.

The first real program is [`examples/jq.wave`](examples/jq.wave), a JSON query tool in the style of `jq`. On one 40 MB file it
was faster than `jq` 1.7.1 on all five queries timed, and slower than Node, whose parser is hand-tuned native code, on four of them. It covers a small part of what `jq`
does. [What it showed about the language](experiments/jq/LOG.md) is written down, complaints included.

**The name might change too.** An unrelated language called [Wave](https://github.com/wavefnd/Wave) already exists.

## Try it

You need a recent stable [Rust](https://rustup.rs), and Clang to build native programs.

```sh
cargo run -- run examples/calc.wave "2 + 3 * 4"     # prints 14
cargo run -- build examples/calc.wave -o calc       # a native program: ./calc "2 + 3 * 4"
cargo run -- check examples/graph.wave              # checks every rule, then runs its examples and tests
cargo run -- check --mutate examples/words.wave     # also says which broken bodies no contract or example notices
cargo run -- check --fuzz examples/account.wave     # also looks for calls that `requires` allows and that trap
cargo run -- check --json FILE                      # one JSON record per problem, with fixes; --fix makes the safe ones
cargo run -- explain E0312                          # the rule behind a code, a program it refuses and one that is fine
cargo run -- fmt FILE                               # the one layout
cargo run -- edit FILE < request.json               # changes by definition and hash, refused when they are out of date
cargo run -- context examples/calc.wave calc.eval     # what to know before changing a definition, within a budget of tokens
cargo run -- facts examples/calc.wave calc.eval       # how it may trap, which checks are left, its stack and loops
cargo test
```

You are welcome to experiment with it, break it and open issues. The most useful report is a program that the checker accepts
and should not, or refuses and should not.

## Call it from C, Rust or another language

Mark a function with `pub extern fn`, and build the file as a library:

```sh
cargo run -- build --lib examples/tally.wave -o tally      # libtally.a, a shared library, and tally.h
cargo run -- build examples/sqlite/sqlite.wave             # every declaration is compared with sqlite3.h
clang -I . examples/tally.c libtally.a -lm -o tally_c      # and ./tally_c "a b" "b c"
rustc examples/tally.rs -C link-arg=libtally.a -o tally_rs
```

Whatever can call C can call the library. It needs no start, installs no signal handlers, and may be called from any thread.
[`examples/tally.wave`](examples/tally.wave) shows how a function takes a list, fails, and gives C something to keep.

## Read more

- [`SPEC.md`](SPEC.md): the whole language, with the roadmap to 1.0
- [`examples/`](examples): programs to start from, such as a file search tool and an HTTP server. `blink` needs a later version
- [`EVIDENCE.md`](EVIDENCE.md), [`proofs/`](proofs) and [`experiments/`](experiments): what is proved, what is measured and what is neither
- [`TEARDOWN.md`](TEARDOWN.md): what was wrong with the previous design, [`SPEC-v5-original.md`](SPEC-v5-original.md)

## License

[MIT](LICENSE)
