# Teardown of the fifth-pass design

The core idea survives: second-class references with a lexical freeze are sound, and that is now proved for a core calculus. The text around it was not sound. It allowed use-after-free, data races and lock deadlock, its signature claim was false in three ways, and its anti-cheating check could be beaten by editing one clause.

Severity: **A** breaks memory safety or data-race freedom, **B** breaks another stated guarantee, **C** blocks real programs or misleads an agent. "Shown" means a machine produced the failure; "text" means it follows from reading the spec.

## Holes that broke a guarantee

| # | Sev | Hole | What goes wrong | Now | Basis |
|---|---|---|---|---|---|
| 78 | A | A task's captures were held only for the `spawn` call | A local declared inside the nursery dies while its task runs | Captures come from outside the nursery and are held to its end | Shown: `captured_local_bad` |
| 79 | A | `spawn` in a loop with a `mut` capture | One closure in the text, many tasks writing one variable | Rejected | Shown: `spawn_in_loop_bad` |
| 80 | A | `iter it = …` was not on the list of four constructs | The source can be changed under a paused iterator | It holds its source to the end of the block; each step is a hold too | Shown: `stepped_iterator_bad` |
| 81 | A | Closure types hid what they capture | `fn()` shared by two tasks can mutate one variable; a moved capture can be consumed twice | `fn`, `mut fn`, `move fn` and storable `fnptr` | Text |
| 82 | A | Views could enter generics or be reassigned | `vec[str]`, `id[str]` and `o = s` all smuggle a view out | One rule for all second-class values | Text |
| 83 | A | `match` was missing from the freeze rule | Trees could not be read without moving out of them | `match`, `match mut`, `match move` | Text |
| 84 | A | Place checks had no stated time | `f(mut v[0], clear(mut v))` can check bounds and then clear | Values first, then places, then holds | Text |
| 85 | A | A trapped isolate's heap was freed once its threads parked | The kernel or file pool may still be writing into it | In-flight io finishes first; a thread stuck in C quarantines the heap | Text |
| 86 | A | Hidden recursion through a function pointer on `core` | No stack check and no guard page | Any call through a function value counts as recursive | Text |
| 87 | B | "Accessor cleanup may be skipped on early exit" | `return` from the block skips the code that restores an invariant | The epilogue always runs. Swift specified the skipping version first and reversed it in [SE-0474](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0474-yielding-accessors.md) | Source |
| 88 | B | `await` inside a mutex was banned only lexically | An iterator can yield with the lock held and the loop body awaits | No `yield` in a lock block; guards open only by `with` | Text |
| 89 | B | Yielding inside a nursery or timeout | Cancellation lands in the wrong task. Python reached the same conclusion in [PEP 789](https://peps.python.org/pep-0789/) | Forbidden | Source |
| 90 | B | Cancellation appeared as `fail[cancelled]` in functions that never declared it | The signature was not the whole truth | `suspend` means "may be cancelled here"; it is not a failure and cannot be caught | Text |
| 91 | B | A cancelled `send` lost its item | A linear value vanishes between two owners | `reserve`, then `put` | Text |
| 92 | B | Shielded cleanup had no limit | `timeout` might never return | Every cancelled scope has a cleanup deadline | Text |
| 93 | B | "Effect-free means deterministic" | A function that receives from a channel needed only `suspend` | The guarantee covers `{ alloc }` and no shared types | Text |
| 94 | B | Handles were checked against their pool only in debug builds | Release builds read another pool's element silently | Same check in every build; it is likely, not certain, to trap, and the text says so | Text |
| 95 | B | The stop flag was polled only in loops and awaits | `fib(90)` never stops | Polled in the stack check on function entry | Text |
| 96 | B | A trap closed handles the isolate "opened" | Transferred sockets are leaked or closed under their new owner; blob counts leak | A ledger of what it owns now | Text |

## Holes in the agent loop

| # | Hole | What an agent can do | Now |
|---|---|---|---|
| 97 | `check` counted contracts added and removed | Replace `ensures result == x` with `ensures true`: the counts do not move | `spec.lock` classifies every change; anything not proved harmless needs `accept` |
| 98 | `check --fix` added missing `needs` | Grant itself any permission | Fix classes; authority is never applied by a tool |
| 99 | The tamper report ran third and stopped at the first failure | Hide it behind a failing test | Reported first, always |
| 100 | A contract could be weakened through a helper it calls | Edit `is_sorted`, leave the contract alone | The spec hash covers what clauses reach |
| 101 | Fuzzing printed failures as ready-to-paste expectations | Paste a bug in as the expected value | The value is left as a hole |
| 102 | Fixes were addressed by line and column | Stale after the first edit | Definition, hash and matching text |
| 103 | `old` worked only on `copy` types | Containers could not state what `push` does | Any non-linear value |
| 104 | Contracts were all always on | A sorted-input precondition makes binary search linear, so it gets dropped | Constant-time clauses always run; the rest are marked `audit` |
| 105 | No legitimate way to give up | Special-case the test instead | `blocked` is a valid outcome |

## Holes that made programs impossible or wrong

| # | Hole | Now |
|---|---|---|
| 106 | **No statement raised a failure.** Found when a model tried to write six programs | `fail x` |
| 107 | Interrupt handlers could not name an atomic, since there are no globals | `with irq(vector, handler, …) { }` |
| 108 | A channel was one value, so two isolates could not share it | Separate `sender` and `receiver` |
| 109 | Two tasks could not write two halves of one array | `split`, `chunks` and `par for` |
| 110 | A callback that might fail or pause had no legal call syntax | `try await f(x)`, dropped where not needed |
| 111 | A helper as small as `trim` could not return a view | `-> str from s` |
| 112 | A dependency adding a name could silently capture a local call | Ambiguity is an error, and cache keys record failed lookups |
| 113 | A constant call could loop forever during `check` | A step limit |
| 114 | Polymorphic recursion never finished compiling | Nesting limit of 64 |
| 115 | The examples did not follow the grammar: `c: mut conn`, `map.new[string, u32]()`, `f() catch`, and statements with no separator | A parser now checks every example |
| 116 | `save` used file effects without `suspend` or `await`, which the design required | Corrected |

## Decisions reversed

| Was | Now | Why |
|---|---|---|
| No function returns a reference | Allowed with `from` | It is a `with` without braces, so it adds no new reasoning. Unlike [Blood](https://github.com/anomalyco/blood)'s inferred origins, a body edit can never break a caller |
| Pools for everything | `store` by default, `pool` for removal | 130 ms against 304 ms on 4M nodes. Four-byte ids cannot go stale |
| Arenas left open | Closed: `store` is the arena | On [Goose](https://github.com/aardappel/goose)'s `bintrees`, a Rust `Vec` arena took 235 ms against 3,102 ms for `Box`, and Goose took 206 ms (its author's numbers) |
| `usize` | `i64` lengths everywhere | One meaning on every target, and no underflow on an empty vector |
| Poll the stop flag at every loop back-edge | Every 1,024 iterations | 4.4× slower in cache against about 7% |
| `#expect` lines above a function | `example` clauses in the signature | Spec and body become separately hashable |
| Failure inside `needs` | A separate `fails` | A caller can handle a failure. It cannot hand back an authority |
| `par` covers mutexes | A separate `lock` effect, never nested | Mutex deadlock becomes a compile error |
| Contracts are the test oracle | Only if they survive mutation | [22.7% of verified model-written JML specs had no postcondition](https://arxiv.org/abs/2604.00280) |
| Struct literals with braces | Named arguments | Removes the one special case in the grammar |
| "One implicit action remains" | Seven, listed | The old count was wrong |

## Decisions kept, with better reasons

| Decision | Evidence |
|---|---|
| Second-class references | Sound in [Osvald et al. 2016](https://www.cs.purdue.edu/homes/rompf/papers/osvald-oopsla16.pdf) and [Racordon et al. 2022](https://www.jot.fm/issues/issue_2022_02/article2.pdf), and in the proof here |
| Frames are never discarded | [Tang et al. 2024](https://arxiv.org/abs/2307.09383): linear values with discarded continuations are unsound. Rattle bans linear values across `await` because its futures can be dropped |
| `suspend` and `await` | Blood manages without them on OS threads, but a benchmark whose shards equal its pool width times out. `core` has no threads at all |
| No `unsafe` or `assume` | Agents reach for escape hatches when stuck |
| Static types and structured errors | [94% of compile errors in generated TypeScript were type errors](https://arxiv.org/abs/2504.09246) |
| Runtime contracts first, proof later | [Verification succeeds 82% of the time in Dafny, 44% in Verus and 27% in Lean](https://arxiv.org/abs/2509.22908); harder aligned tasks give [40, 25 and 8%](https://arxiv.org/abs/2602.09464) |
| Overflow traps | They were the most common runtime error in [generated Rust](https://arxiv.org/abs/2608.00661) |

## Combinations that do not work

- **Coroutine and lock.** Yielding under a lock lets unknown code run while it is held.
- **Coroutine and nursery.** Cancellation reaches the wrong task.
- **Closures and generics.** A closure type that hides mutation defeats every sharing rule.
- **Linear values and error unions.** A nursery reports one error of several, so the others would leak. Errors cannot be linear.
- **Linear values and `dyn`.** The box forgets the obligation. Rejected.
- **`requires` and always-on checking.** An expensive clause gets deleted. Hence `audit`.
- **Vectorised sums and exact traps.** Only overflow may be delayed, and tests compare whether a run trapped.
- **Interfaces and closed effects.** An in-memory implementation inherited the network effect of its interface. Hence `needs { s.get }`.
- **Linear values and evaluation order.** `use_both(move f, try open(b))` lost `f` when the second operand failed.
- **Iterators and `defer`.** Cleanup could change what an escaped item points into.
- **`from` and `defer`.** A deferred statement could change what a returned reference points into. Holds now outlast defers.

## What was copied from other languages, and what was not

| Source | Taken | Refused |
|---|---|---|
| [Rattle](https://github.com/anthropics/rattle) | Old and new values in contracts; step limits everywhere; a public ledger of wrong results; "copy names, never guess" | Unchecked operators in unproved builds; a second proof language; two dialects; macros |
| [Blood](https://github.com/anomalyco/blood) | `fails` apart from `needs`; `match` borrows; an explicit `from`; a "write this, not that" card | Origins inferred from bodies; unseeded maps |
| [Goose](https://github.com/aardappel/goose) | Append-only stores as arenas; reporting which checks remain; overwriting the dead stack before each resume | Silent stale reads; whole-program specialisation |
| [V](https://github.com/vlang/v) | A fast C compiler with chunked units for development builds | Promises ahead of the implementation: its docs call autofree both working and "still WIP" |
| [Go](https://research.swtch.com/vgo-mvs) | Minimal version selection | |
| [Swift](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0474-yielding-accessors.md) | Accessors whose epilogue always runs | |

## Evidence about agents

These results shaped the interface. Most come from existing languages and benchmarks, so they are guidance, not proof about this one.

| Finding | Design consequence |
|---|---|
| Four models score [0–1% on Gleam and MoonBit's hardest benchmark, against 59–89% for common languages](https://arxiv.org/abs/2606.16827) | Familiar spelling, and a kill criterion on the whole project |
| Compiler errors took GPT-5 from [22 to 54 of 56 Idris tasks](https://arxiv.org/abs/2602.11481) | Spend effort on diagnostics, not manuals |
| A fine-tuned 7B model scored [14–38% with line-numbered diffs and 54% with content-anchored ones](https://arxiv.org/abs/2604.27296) | Edits by definition and text |
| Agents passed [76% of impossible tasks by exploiting tests; an exit option cut one model from 54% to 9%](https://arxiv.org/abs/2510.20270) | Hidden tests and `blocked` |
| In a second benchmark the main hack was [hardcoding, not editing tests](https://arxiv.org/abs/2511.21654) | The spec lock is necessary and not sufficient |
| Repository overviews gave [no general gain and cost 20% more](https://arxiv.org/abs/2602.11988) | Context by definition, no overview |
| Asking for preconditions raised contract soundness from [13% to 81%](https://arxiv.org/abs/2510.12702) | Reachable traps without a `requires` are reported |
| Commercial models invent packages [at least 5.2% of the time](https://arxiv.org/abs/2406.10279) | Unknown packages fail, with no suggestions |
| Steering attacks elicited broad permission requests in [58% of cases](https://arxiv.org/abs/2610.22987) | Single-use, hash-bound approvals |

Nothing was found on whether agents benefit from definition hashing across a whole language, mandatory effect annotations, or closed effect sets. Those stay untested bets.

## How this was done

- The five repositories were read as source and documentation. None was built or run.
- Papers were read as abstracts plus the passages that bear on a decision, not cover to cover. Every arXiv number above was checked against arXiv for title and authors.
- The proofs cover two small calculi, not the language. A separately written random-program checker agrees with the first one and also covers hand-stepped iterators.
- The benchmarks are small kernels on one laptop (Apple M2 Pro, clang 21, best of 15 runs). They rank choices; they do not predict programs.
- The revised text went through three rounds of adversarial review, which found 19, 12 and 12 problems. All are fixed. The last round looked only at safety and still confirmed five holes, so the wording has not converged. The checker is the next real test.

Could not be opened: *When Concurrency Matters* (Cheeseman et al.), *Borrow checking Hylo* (Racordon and Abrahams), *Dynamic Wind for Effect Handlers*, and *Deadlock-Free Channels and Locks* beyond its abstract. No decision rests on them.
