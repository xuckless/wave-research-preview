# Wave (working name)

The 0.1 checker and interpreter, in Rust with no dependencies:

```sh
cargo run -- check examples/graph.wave              # every rule, then its examples and tests
cargo run -- run examples/calc.wave "2 + 3 * 4"     # the same, then main
cargo test                                          # everything
```

Of version 0.1 in `SPEC.md`, still missing: JSON diagnostics with fixes, `explain`, `edit`, `fmt`, the C backend and
calling C, vacuity checks that run inputs, and the ban on lending a field that an invariant mentions.

| Path | What it is |
|---|---|
| `SPEC.md` | The current design |
| `TEARDOWN.md` | What was wrong with the previous one, with evidence |
| `EVIDENCE.md` | Results on references, private effects and solvers |
| `SPEC-v5-original.md` | The previous design, exported from the Claude Doc |
| `proofs/Freeze.lean` | Holds: no dangling reference, no race, in any interleaving |
| `proofs/Linear.lean` | Linear values: consumed exactly once on every exit |
| `proofs/Roots.lean` | Roots, `from`, closures and `match`: no dangling reference across calls |
| `proofs/Joined.lean` | Both together: nurseries, calls and returned references in every interleaving |
| `proofs/Blocks.lean` | One overflow check per block of a sum misses nothing |
| `proofs/Hook.lean` | A callback that C keeps never touches freed or shared state |
| `experiments/` | Benchmarks, two random-program checkers, the Go effect measurement and the Dafny runs; output in `experiments/out/` |
| `experiments/perf/` | Ten kernels as plain, checked and block-checked C, the same in Rust, and a test that block checks trap when they should |
| `experiments/ccall/` | Cost of calling C directly and through cgo, and a wrong binding that Clang rejects |
| `experiments/atomics.c`, `experiments/twolibs/` | Cost of atomics; two Wave libraries in one process |
| `experiments/framac/` | Contracts against Frama-C on 175 planted bugs; `run.sh` needs Docker |
| `experiments/hook/` | Prototype for callbacks that C keeps, its stress test and its cost |
| `experiments/export/` | A small exported library called from C, C++, Rust, Swift, Go and Python |
| `src/` | The checker and interpreter; `src/std.wave` declares the library |
| `tests/` | Programs that must pass, and one or more per rule that must be refused |
| `tools/parse.py` | Second parser for the published grammar |
| `tools/mutate.py` | Switches off each check in turn; every one must be noticed |
| `examples/` | Programs written from the spec; `blink`, `client`, `echo` and `hashmap` use features after 0.1 and are refused by name |

```
for f in Freeze Linear Roots Joined Blocks Hook; do lean proofs/$f.lean; done      # Lean 4.37.1, no libraries
python3 tools/parse.py SPEC.md examples/*.wave
python3 experiments/freeze_fuzz.py none 11 300000       # try coro, restore, scope or spawnfreeze to see a rule fail
python3 experiments/roots_fuzz.py none 11 125000         # or the name of a rule, to switch it off
(cd experiments/effhide && go build) && experiments/effhide/effhide <go module>   # DIRECT=1 for direct calls only
cc -O2 experiments/checks.c -o checks && ./checks
python3 experiments/cgen.py
(cd experiments/perf && cc -O3 -fno-strict-aliasing -ffp-contract=off kernels.c stop.c -o /tmp/kernels && /tmp/kernels)
(cd experiments/perf && cc -O3 -w traps.c stop.c -o /tmp/traps && /tmp/traps)
```
