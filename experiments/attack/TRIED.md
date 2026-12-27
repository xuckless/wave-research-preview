# What was tried against the older core

One line each: what, what was expected, what happened, and the state (commit and date). "f57f0462" is where the work began.
Nothing here is proved; "held" means the programs that were written did not get past it.

## Table of claims: the rows tested and not proved, and what is not modelled

| Tried | Expected | Happened | State |
|---|---|---|---|
| defer, errdefer, early return, temporaries, access epilogues and iter fn: moved, assigned and lent values | refused or right | held, but see the copy that left a block (below) | f57f0462, 2026-12-27 |
| errdefer that uses a value moved before or after, with a new value, and in one arm | refused or disarmed | held, as SPEC says | f57f0462 |
| errdefer of an access fn or iter fn when the caller's block fails or is cancelled | silent in SPEC | never runs, since the fn itself did not fail; the same in all modes | f57f0462 |
| linear values: break, continue, catch, else, is, and, chain, while condition | E0402 or E0207 | held | f57f0462 |
| linear values through generics with any, `_` patterns, box, dyn, arrays, maps, options, result, closures, tasks | refused | held | f57f0462 |
| from with a path: wider place in a body, yield, box, generic struct, swap and assign around it, box auto deref overlap | E0306 or E0312 | held | f57f0462 |
| match arms that hold nothing: copies of copy structs, options in options, alternatives, a place the arm changes | copies kept | held, interpreted and compiled | f57f0462 |
| spawn inside with, match, for and let; nurseries in nurseries | E0704 or right | held | f57f0462 |
| views in containers: array literal, catch | refused or held | FOUND: accepted and unheld, use after free. Mended | 769e6ef9 |
| views in containers: some, ok, generic struct and call, box, typed lists, closures, returned references | refused | held | f57f0462 |
| lists and results of views after the mend: every way to change them, spawn, return, narrower from | held or refused | held | 769e6ef9 |
| contracts and invariants with mut, swap_places, defer, tasks, access fn, failure | trap | held for the type itself | f57f0462 |
| invariant of a type inside a struct, vec or option, built or changed by a public function | SPEC: checked when built | NOT checked. Open, see below | f57f0462 |
| invariant after a public function was cancelled | SPEC: checked | NOT checked. Open, see below | f57f0462 |
| effects through iter fn, access fn, contracts, constants, defer, function values | E0502 and the like | held | f57f0462 |
| data copied out of an isolate: map, pool, store, ringbuf, buf, box, long lists; questions and answers | equal in all modes | held | f57f0462 |

## Where two features meet

| Tried | Expected | Happened | State |
|---|---|---|---|
| alternatives with copies and lent or moved parts, match mut and match of a fresh value | no leak, same output | held, with --sanitize | f57f0462 |
| access fn and iter fn under tasks, cancel and isolates; pausing after yield or in cleanup | E0408 or right | held | f57f0462 |
| cancel at each of 14 times: for move, iter fn, access fn, match, linear cleanup, drain, channel, nursery | no leak, no double free | held, with --sanitize and --threads | f57f0462 |
| values kept across await: operands, places, lists, matched parts | same as interpreter | held, both lowerings | f57f0462 |
| defer and access epilogue changing an array or copy struct that just left | copy stays | FOUND: interpreter gave the changed one, also in constants. Mended | 7d1b5ef8 |
| constants against run time: numbers, floats, NaN, enums, texts with odd characters, iter and access fn, closures | equal | held but for the find above | f57f0462 |
| ranges that cut characters | trap at the same place | held | f57f0462 |
| else and is within defer, loops and tasks | refused or right | held | f57f0462 |

| tools/fuzz.py taught to change an array after it left a block: with the mend out, 5 of 43 programs differed; with it, 0 of 113 | finds it | finds it | 7d1b5ef8 |
| tools/holes.py and the list of views: the interpreter copies the views into the list, so no run without sanitizers sees it | - | not taught; no generator in tools/ could have found it | 769e6ef9 |
| a copy type with an array as an argument, while a later operand changes it: `f(x, bump(mut x))` | silent in SPEC | the array is read after, a number before; the same in all modes | 7d1b5ef8 |

## Emitted C

| Tried | Expected | Happened | State |
|---|---|---|---|
| order of evaluation: calls that change what an earlier operand read, structs, lists, texts, chains | as interpreted | held | f57f0462 |
| order of traps in one expression | the same trap | held | f57f0462 |
| restrict: the same place twice through mut and read parameters, big copy structs, boxes | E0312 | held | f57f0462 |
| __builtin_assume (index_natural, wave_under, wave_behind): read naturals, under and behind in emit.rs | no write missed | no program found; read only, not attacked at random beyond tools/fuzz.py | f57f0462 |
| loops over every width at both ends, numbers behind them, `while` with long steps | the same in all modes | FOUND: a loop over `u64` past 2^63 ran on for ever, a long step overflowed. Mended; the facts on `behind` and `under` are left out now (EVIDENCE.md) | a20fb8c2, 2026-12-27 |
| conversions between floats and integers at their edges | trap or value | held | f57f0462 |
| memcmp and padding, hashing | only plain numbers | read only | f57f0462 |
| room made before a loop (room.rs) | no more than before | read only | f57f0462 |

- SPEC said references are never put in a container, and the library did it with a list and a `catch`: both are views
  themselves now, and `array[str, 2]` and `result[str, err]` may be written. Field, result of a function, `move`
  capture, generic, channel, temporary and isolate by `move`: refused. A task and an isolate that only read one: as with
  any view. 2026-12-27.

- `f(x, bump(mut x))` for an array, a struct with one, a string, a slice: `f` saw the changed `x`. `E0312` now, also
  where `x` is lent as `mut`. Fields of a struct being built, items of a list, pieces of a text, sides of an operator
  and indexes were worth what they were already. `x[bump(mut x)]`, `x[0] += bump(mut x)` and `x[bump(mut x)] = x`
  still see the change: the place is resolved after the operands. 2026-12-27.

- Rules that look at written types, against values whose type nobody wrote (list, `catch`, `ok`, `some`, match arms,
  solved generics, closures, lending functions as values, `impl` against its interface, `dyn`): nothing found beyond the
  list and `catch` above. A closure is only written as an argument, so no result type of one is ever unchecked.
  2026-12-27.

- One function or value lent once and used by several threads, under ThreadSanitizer, after the shared frame of items
  was mended: items that call `f` through a helper, a closure, an alias, a choice, an interface method, an `iter fn`, an
  `access fn` or a `defer` are all refused without `alloc` (`E0503`); with it the run is clean. One sender and one
  receiver shared by items: clean. 2026-12-27. Not tried: a `dyn` or a struct that holds something of C in items.

## What the C tells Clang

Read and probed 2026-12-27, nothing found. Not attacked: the quick loops of `quick.rs` beyond what `fuzz.py` draws,
and `__builtin_unreachable` in `tasks.h`. One pointer twice into an export is C's mistake, as SPEC.md says.

| Said | Because | Tried against it |
|---|---|---|
| `restrict` on a `mut` parameter and `mut` slice | No two arguments reach one place (`E0312`) | One array twice, two items of a list, two ranges, beside a reference, under `with` and `lock`: refused |
| `i >= 0` before an index (`naturals`) | Every write is natural and it is never lent as `mut` | `yield mut` of a local of an `access fn`: refused (`E0304`). Other writes read in the code |
| `n < end` at the start of a turn (`behind`) | `n` begins at or below the loop and grows by one, at most once a turn | Loops and closures around the `+= 1`, read in the code |
| `i < limit` in a `while` (`under`) | The condition calls nothing but `len` | Read in the code |
| `len <= 2^62 / size` | No list is longer | Elements of size zero |

- A mutex taken again while one is held: directly, in a `par for`, a function that does, a closure, a `defer`, an
  `access fn`, an `iter fn`, a `show` and a function asked from an isolate are each refused. 2026-12-27.

## Every kind of expression, and where the roots of a view of that kind come from

Since 2026-12-27 the class of the type decides: what is a view refers into all that its parts do. Every build stops
with an internal error where a view holds nothing though a part of it holds something.

- Found before that: `ok(s)` typed by a caught view held nothing, and the text could be freed under it. `E0312` now.
- `Int`, `Float`, `Bool`, `Str`, `File`, `Const`, `FnName`, `NoRef`, `End`, `Bad`: no roots, it lasts as long as the program.
- `Local`: the variable.
- `Field`, `Index`: what they are a part of.
- `Struct`, `Variant` (`some`, `ok`, `err`), `Array`: all parts.
- `Call`: the arguments that `from` names, or all of them for an `access fn` or `iter fn`. A function value and a C
  function return no view (not attacked further).
- `Closure`: what it captures.
- `SomeRef`, `MutRef`: the place.
- `Move`: the place, or what it moves.
- `Try`, `CatchResult`: what the call gave. `CatchBlock`: that, and its block.
- `Block`, `If`, `Match`, `With`, `Nursery`: every arm. A `let` or a binding stands for its own roots when it leaves.
- `Lock`: the mutexes.
- `Old`: read on entry, where only clauses look at it.
- `Range`, `Binary`, `Join`, `Neg`, `Not`, `BitNot`, `Convert`, `Truncate`, `Box`, `Dyn`, `Copy`, `Spawn`, `Quant`,
  `Return`, `Fail`, `Break`, `Continue`: never a view. The compiler stops if one is.

## Decided by the owner, and built

- An invariant broken inside a struct, an `option` or a variant that a public function hands back or has as `mut`:
  was not looked at. A trap now; the items of arrays, lists, maps and pools, and a `box`, with `--audit` alone.
  2026-12-27.
- The same for a generic public function, interpreted: expected the trap that compiled code gives, got none. Mended with
  the same change. 2026-12-27.
- A value behind a `mutex` or a `dyn`, broken by a public function that only reads them: not looked at, and SPEC says so
  now. 2026-12-27, not tried beyond that.
- A public function cancelled between breaking what it has as `mut` and mending it: nothing was looked at. A trap now,
  also through a nursery of its own; `defer` and the epilogue of an `access fn` run first. 2026-12-27.

## Open, for the owner to decide

Nothing from the first round.

## Generators that were deleted, given five planted mistakes each

One line each, 2026-12-27: what was planted and noticed, run for 25 to 200 s against this state.

- `exports`: a negative length and a null list with a length were noticed; a length no list has was not (C never passed one; it does now, and it is noticed); an empty null list left as it is and a half changed object used again are not. Back.
- `nests`: rows of a drop, a last element, a row's last word, keys of a map and the first slot of a pool: all noticed. Not decided: whether `holes.py`, `fuzz.py` or the cargo tests notice them too (see below).
- `shapes`: four mistakes of the memory rules noticed; that what a task holds is not held was not, also with a draw that reaches for it. Stays deleted.
- `split`: a shared C name, private things seen and one name imported twice were noticed; a missing import and a private field of another module were not. It also no longer fits the language (circles, `E0608`, 18 programs with names it cannot cut). Stays deleted.

Unfinished: `nests` comes back, short, with its row in AGENTS.md, if one of these five is noticed by none of `holes.py` (25 s),
`fuzz.py` (25 s) and `cargo test --test programs -- compiled_programs examples_and_tests_hold the_library_holds programs_hold_with`.
Else it stays deleted and its line says so. None of those runs was made. The five, each one edit:
- `src/runtime.h`, `wave_drop_deep`: `if (at > 2) in[1] = (uint64_t)at;` with `at > 3`.
- The same: `len = (int64_t)in[at - 2]` for a `LIST_ROW`, less `(in[at - 2] > 1)`.
- The same: `row_end[-1] = says` left out.
- `src/emit/types.rs`, what is found in a `map`: the keys left out.
- The same for a `pool`: `x[i].live && i` for `x[i].live`.
`nests` itself is `git show ca9c73c0^:tools/nests.py`, and imports `told` and `JOBS` from `shapes`, which is deleted.

## Third round, 2026-12-27: run, nothing found. Unfinished

The programs were not kept.

| Tried | Expected | Happened |
|---|---|---|
| quick loops: 13 lengths around 1,024 and 2,048, trap positions, read and written list, `split`, stepped `while`, 1,088 runs | same as interpreted | held, --sanitize and as shipped |
| byte searches, `simd`, `count`, `sum`, `dot`: lengths 0 to 4,097, 2,032 runs | same | held |
| padding, `ordered.float` with NaN and both zeros, enums of different sizes, options of small types, as keys and in sorts | same | held |
| `dyn` read and mut in items of `par for` and `await par for`, atomics beside plain fields, ThreadSanitizer | clean | held |
| C from items of `par for`: direct, helper, closure, awaited | `E0712` | held |
| sockets, files, processes under short `within`: lent data freed after a cancelled write, late bytes, reused descriptors | nothing lost or foreign | held, also --sanitize and --threads |
| closing twice or using after closing: struct, `with`, closure, half, option | refused | held |
| C through FFI: bounds in `requires`, null, text without an end, `cstr` with a zero, absent slice, a callback, a place for a pointer | trap or as SPEC says | held; only C that breaks its promise of an end was read past it |

Not run: hooks called while they close (`tests/c/hooks.py`); programs that try to make `index_natural`, the lengths and the
room of `room.rs` false (a loop variable changed through a mut call, a closure, `match mut`, `with`; a list shrunk in its loop).
