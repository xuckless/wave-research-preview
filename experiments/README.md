# Proofs and measurements

What each one showed is in `EVIDENCE.md` and in the evidence table of `SPEC.md`. Paths and commands start at the top of the repository.

| Path | What it is |
|---|---|
| `proofs/Freeze.lean` | Holds: no dangling reference, no race, in any interleaving |
| `proofs/Linear.lean` | Linear values: consumed exactly once on every exit |
| `proofs/Roots.lean` | Roots, `from`, closures and `match`: no dangling reference across calls |
| `proofs/Joined.lean` | Both together: nurseries, calls and returned references in every interleaving, with isolates that trap and that ask their caller |
| `proofs/Cancel.lean` | Linear values with tasks: cancelled at any moment, in every interleaving |
| `proofs/Signs.lean` | `needs` and `fails`: no call does more than its signature says |
| `proofs/Tasks.lean` | The same for nurseries: a function answers for the tasks it starts, in every interleaving |
| `proofs/Blocks.lean` | One overflow check per block of a sum misses nothing |
| `proofs/Hook.lean` | A callback that C keeps never touches freed or shared state |
| `proofs/Lock.lean` | Mutexes: one holder, no deadlock, and nothing that a trap left half changed is seen |
| `experiments/` | Benchmarks, two random-program checkers, the Go effect measurement and the Dafny runs; output in `experiments/out/` |
| `experiments/perf/` | Ten kernels as plain, checked and block-checked C, the same in Rust, and a test that block checks trap when they should |
| `experiments/backend/` | Five kernels compiled by `wave build`, against the same in C, and the limits of the block sum with each of them set wrong; output in `run.out` |
| `experiments/ccall/` | Cost of calling C directly and through cgo, and a wrong binding that Clang rejects |
| `experiments/atomics.c`, `experiments/twolibs/` | Cost of atomics; two Wave libraries in one process |
| `experiments/framac/` | Contracts against Frama-C on 175 planted bugs; `run.sh` needs Docker |
| `experiments/hook/` | Prototype for callbacks that C keeps, its stress test and its cost |
| `experiments/mutex/` | A `mutex` against `pthread_mutex_t` of C and `sync.Mutex` of Go, free and with four threads; `run.py` builds the three and runs them in turns, output of one busy machine in `run.out` |
| `experiments/away/` | What `await isolate.run` costs on `examples/server.wave`, with several times for the first start; `trial.py` measures |
| `experiments/outside/` | What a question by `isolate.outside` costs, alone and in a server with its connections outside; `compare.py` |
| `experiments/bind/` | A prototype of `wave bind` on zlib, SQLite and SDL: what it drafts, what a person must decide and what Wave cannot say, and a program on SQLite; `README.md`, output in `count.out` |
| `experiments/export/` | A small exported library called from C, C++, Rust, Swift, Go and Python |
| `experiments/async/` | Tasks lowered to C by hand: an echo server on libratev, both lowerings compared, what a wait costs, and the plan for 0.3; `run.sh DIR` fetches libratev |
| `experiments/bugs/` | Twenty-one documented bugs (Heartbleed, Binder, Log4Shell and others) in C and again in Wave: what the compiler refuses, what traps and what survives; `RESULTS.md` |
| `experiments/search/` | `examples/search.wave` against the same steps in C, `rg` and `grep`, on 1 to all cores: time, work and memory; `compare.py`, output in `compare.out` for macOS and `compare-linux.out`, both from before `find` looked for two bytes; `race.py` adds `bgrep` of Blood, output in `race.out` |
| `experiments/pattern/` | `pattern` against Go's `regexp` and Python's `re`, on a log made from a seed and on the files of this repository: `compare.py`, output in `compare.out` |
| `experiments/words/` | What the library, the examples and the packages write again and again, and what a shorter form would save, for 0.7: `count.py` makes each change in memory and counts lines, words and tokens before and after, output in `count.out`; `repeated.py` finds repeated sequences of tokens, output in `repeated.out` |
| `experiments/library/` | The modules of the library that are written in Wave, each against the same work in plain C: `compare.py` |
| `experiments/formats/` | `json` and `deflate` against what others use for JSON and gzip, and what the checks cost; `run.py`, output of one machine in `formats.out` |
| `experiments/pages/` | Pages of 2 MiB on Linux: what they give, how long one touch of memory may then take, and why Wave does not ask for them |
| `experiments/par/causes.py` | Where a map, a filter and a sort on several threads lose their time, part by part, and what other ways to join give; output of one machine in `causes.out` |
| `experiments/async/bench/` | What Wave's tasks will be measured against: echo and HTTP servers in C, Go and Rust, one load generator, and `run.py` |

```
for f in Freeze Linear Roots Joined Cancel Signs Tasks Blocks Hook Lock; do lean proofs/$f.lean; done      # Lean 4.36.0, no libraries
python3 tools/parse.py SPEC.md examples/*.wave
python3 experiments/freeze_fuzz.py none 11 300000       # try coro, restore, scope or spawnfreeze to see a rule fail
python3 experiments/roots_fuzz.py none 11 125000         # or the name of a rule, to switch it off
(cd experiments/effhide && go build) && experiments/effhide/effhide <go module>   # DIRECT=1 for direct calls only
cc -O2 experiments/checks.c -o checks && ./checks
python3 experiments/cgen.py
(cd experiments/perf && cc -O3 -fno-strict-aliasing -ffp-contract=off kernels.c stop.c -o /tmp/kernels && /tmp/kernels)
(cd experiments/perf && cc -O3 -w traps.c stop.c -o /tmp/traps && /tmp/traps)
```
