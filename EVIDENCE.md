# Evidence for references, effects and proofs

The reference rules hold up, private effect clauses earn their tokens, and solvers prove enough to be worth building for. Each result has limits, listed with it.

| Topic | Result | Strength |
|---|---|---|
| Roots, `from`, closures, `match` | Sound for a core calculus | Proved in Lean, plus 742,064 random programs with no dangling use |
| `needs` on private functions | Keep it mandatory | Measured: public clauses alone miss 19% to 69% of planted effects |
| Solvers for contracts | Useful for index, range and call checks. Weak on loops and `audit` clauses | Measured on 654 Dafny programs and 15 functions like those in the spec |

## Reference rules

`proofs/Roots.lean` proves that an accepted program never touches a dead reference, whatever its branches do and however deep its calls nest. Each function is checked once, against its own `from` clause. The proof has no gaps and uses only Lean's standard axioms.

A separate program, `experiments/roots_fuzz.py`, was written from the spec's wording. It also covers temporaries, `defer`, early `return`, field places, accessor epilogues and iterators. Each rule was then switched off to see whether it matters:

| Rule switched off | Faulty programs in about 39,700 accepted |
|---|---|
| Distinct places only if fields differ | 919 |
| Two `mut` arguments may not overlap | 641 |
| A local may not leave its block | 441 |
| Operands hold from evaluation | 219 |
| `let` may not hold a temporary | 174 |
| `match` holds its subject | 127 |
| A name leaving its block becomes its roots | 94 |
| Holds outlast `defer` | 73 |
| A closure holds every capture | 60 |
| An accessor holds all its arguments | 42 |
| Roots come from every arm | 33 |
| Bodies are checked against `from` | 8 |
| Items of a `mut` iterator stay in the loop | 1 |
| None | 0 in 742,064 |

**Limits.** The model is sequential. Tasks are covered by `proofs/Freeze.lean`, and the two are not joined yet. A closure counts as the most its captures allow. The last two rules rarely fail at random, so they are the least tested.

## Effects on private functions

An effect was planted in each private function of ten Go programs: bbolt, Caddy, the GitHub CLI, fzf, Glow, Lazygit, rclone, restic, Task and yq. A clause on that function always notices. Clauses on public functions notice only if some public caller lacked the effect.

| How calls are resolved | Planted | Missed by public clauses | Range by program |
|---|---|---|---|
| Direct calls only | 51,858 | 18.8% | 3% to 25% |
| Dynamic calls included | 46,810 | 69.0% | 37% to 81% |

The first count misses real calls and the second invents some, so the true share probably lies between. The case that matters is a pure helper that starts writing files under a caller that already writes files.

| Cost | Value | Measured on |
|---|---|---|
| Private clauses, share of tokens | 5.1% (277 of 5,457) | The spec's code and six examples, OpenAI's o200k tokenizer |
| Of that, empty `needs {}` clauses | 0.7% | Same |
| Private functions carrying a clause in [Blood](https://github.com/anomalyco/blood), which omits empty ones | 12.7% of 58,821 | Its own source |
| Private clauses to edit when an effect is added | Median 1 to 6, 90th percentile up to 122 | The ten Go programs |

- **For:** [Flix](https://flix.dev/principles/) and Blood also require clauses on private functions. Flix does so to place blame for errors.
- **Against:** no language surveyed requires them only on public functions, and no study tests the choice directly. Security tools such as [Capslock](https://github.com/google/capslock) derive effects by analysis. [GoLeash](https://arxiv.org/abs/2505.11016) stopped 98% of simulated attacks with package-level limits alone.
- **Unknown:** whether an agent that sees the error questions the effect or just adds it.

## Contracts and solvers

[DafnyBench](https://arxiv.org/abs/2406.08467) supplies programs with loop invariants and assertions stripped out. Only programs whose original verifies are counted, so nearly every obligation is provable with the right hints.

| Obligation in method bodies | Proved without hints |
|---|---|
| Precondition at a call | 97.6% of 2,863 |
| Index and range | 92.5% of 2,273 |
| Postcondition | 78.5% of 4,023 |
| Whole program, no loop | 163 of 181 |
| Whole program, with a loop | 38 of 473 |

Dafny's integers do not overflow, so 15 functions like those in the spec were also written with 64-bit integers.

| | With the spec's contracts only | With loop facts, tighter preconditions and lemmas |
|---|---|---|
| Overflow and integer range | 82 of 86 | 99 of 99 |
| Index and range | 18 of 23 | 44 of 44 |
| Postcondition | 21 of 34 | 37 of 37 |

Some of those overflow failures are real: summing a vector and parsing digits both overflow on large input. The annotated file took three rounds to verify and is 44% longer.

| Other systems | Result |
|---|---|
| [Prusti](https://pm.inf.ethz.ch/publications/AstrauskasMuellerPoliSummers19.pdf) on Rust functions with overflow or division checks and no contracts | 52 of 519 verified |
| [Clousot](https://www.microsoft.com/en-us/research/wp-content/uploads/2009/01/pentagons.pdf), range analysis with no solver, on .NET libraries | 88.9% of array accesses |
| [iFACTS](https://www.cse.chalmers.se/edu/course.2017/TDA294/Lectures/Files/aw_altran_spark_slides_sept_2017.pdf), finished SPARK code (vendor figure) | 98.76% of 153,000 conditions |
| [Mariposa](https://repositum.tuwien.at/bitstream/20.500.12708/188825/1/Zhou-2023-Mariposa%20Measuring%20SMT%20Instability%20in%20Automated%20Program%20Verific...-vor.pdf), solver stability | 2.6% of queries unstable |
| [Checked indexing in Rust](https://www.cs.princeton.edu/~npopescu/papers/nader.pdf) | 64.5% of 203 benchmarks changed by under 1% |

Most programs gain little speed from dropping checks, so the main payoff is finding missing preconditions.

### C++26

| C++26 | This language |
|---|---|
| [Which semantic applies](https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2025/p2900r14.pdf) to a check is implementation-defined, and a check may run zero, one or many times | A clause that runs is evaluated once, and a false one traps |
| Undefined behaviour can delete an enforced check | Safe code has no undefined behaviour |
| Postconditions cannot refer to original values, and there are no invariants | `old` and `invariant` |
| In mixed builds, [GCC can drop a check](https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2025/p3829r0.pdf) by assuming another copy ran it | A proof may rest only on clauses proved or checked in the same build |

The first ballot on C++26 failed with [13 in favour, 9 against and 12 abstaining](https://www.theregister.com/a/5309526). In November 2026 the committee kept contracts, added an extension to them, and voted [111 to 9, with 8 abstaining](https://herbsutter.com/2026/11/), to send it out again.

### Rattle

| [Rattle](https://github.com/anthropics/rattle) | This language |
|---|---|
| A build fails unless every proof checks | An unproved check stays as a run-time check |
| No overflow or bounds checks at run time | Always checked unless proved |
| Proof search is limited by steps, not time | Copied |
| 591 known wrong acceptances since 31 August, nearly all found by its own authors | Proved checks stay on in tests and fuzzing, so a wrong proof can be caught |

Rattle publishes no rate for how many proofs succeed automatically.

### Frama-C

Sixteen small functions were written once in C. The same bugs were planted in all of them by script: a flipped comparison, a changed constant, a deleted line. Each was judged three ways, from the same contract clauses and the same 256 random inputs per function. The language has no compiler, so its checks were translated to C by hand.

| Judge | Real bugs found, of 175 | Harmless changes rejected, of 13 |
|---|---|---|
| Contracts and overflow checks alone | 144 | 0 |
| `example` lines alone, one or two per function | 149 | 0 |
| Both, as `check` runs them | 170 | 0 |
| E-ACSL, Frama-C's run-time checker | 135 | 0 |
| WP, Frama-C's prover, with loop hints written by hand | 156 | 3 |
| WP and the same examples | 171 | 3 |

- **The contracts were the weak part, not the checkers.** Nearly every bug that the prover missed was allowed by the contract. One or two examples found most of those.
- **The prover needs help with loops.** With 53 hint clauses it proved all but one goal of the 16 originals. Without them it finished none of the 11 functions that loop.
- **The prover covers every input.** The run-time checks cover only the inputs that were tried. Small functions like these flatter them.
- **E-ACSL 34** does not check `assigns`, and ignored the clauses that compare old array contents, which cost it ten bugs in `reverse`.
- **Two gaps were found in this language.** `withdraw` could change a field that its contract never mentioned, and a clause such as "the true sum, capped" overflowed. `changes` and 128-bit clause arithmetic close them. With an exact clause, the contract of `saturating_add` misses one bug instead of two, and an example catches that one.
- **Cost of a call**, all under x86 emulation, so only the ratios mean much: a clamp takes 1.9 ns in plain C, 4.1 ns with the checks of a release build and 308 ns under E-ACSL. E-ACSL runs every clause, including those that loop.

## Still open

- Whether the joined proof of references and tasks can be extended to locks and isolates.
- How a loop should state the fact a solver needs.
- How agents respond to a missing effect.
