# Wave language design spec

Wave is a working name. An unrelated systems language called Wave already exists ([wavefnd/Wave](https://github.com/wavefnd/Wave)), so the name needs a decision before anything is released.

## Thesis and goals

A signature states everything a caller may rely on: what a function reads, changes, consumes, may fail with, and may do to the outside world. A body can never change whether a caller passes its type, hold, linear or effect checks. Three removals make that checkable one function at a time: no stored references, no global mutable state, and no implicit authority.

The primary author is a coding agent. An agent reads source as text, edits by definition, learns the language from compiler output, and is tempted to weaken whatever blocks it. Humans mostly review signatures, contracts and requests for authority. Where the two audiences conflict, the agent wins on form and the human wins on power.

Three things are not in a signature: a function may trap, may run forever, and may exhaust memory or stack. The compiler reports them as computed facts (`facts`) instead of pretending they are promised.

| Goal | How the design delivers it | Where it stops |
|---|---|---|
| Memory safety without `unsafe` | Single ownership; every reference is held by one lexical construct; runtime-checked bounds and handles | Stale handles and bad indexes are caught at run time. Runtime, backend and linked C are trusted |
| No lifetimes | References are never stored. A returned reference names the parameter it comes from | Structures keep ids and spans where Rust would keep slices |
| Authority is visible | A closed set of effects in every signature, with ceilings per package | Effects say what kind of access, not which file; grants narrow that at run time |
| One language from microcontroller to server | Profiles are allowed effect sets; tasks are state machines of known size | Pausing calls are marked `await` |
| Survives its own bugs | A trap ends one isolate; cleanup time, queues and heaps are bounded | A trap outside of every isolate and every export that says `fails`, or under a C callback, ends the process |
| Hard to cheat | Spec changes are classified, vacuous contracts are rejected, authority is never self-granted | Contracts are tested, not proved |
| Fast loop | Bodies are checked alone; tests run in an interpreter | Release builds still pay for Clang's optimiser |

### How the pieces fit

Each rule is there because another one needs it.

1. **References are never stored.** So a function's signature can say everything about them, and no lifetimes are needed.
2. **A signature says everything.** So each function is checked alone, which makes checking fast, errors local, and edits by several agents mergeable.
3. **A held variable cannot change.** The one rule that stops dangling references also stops data races, so tasks need no second system.
4. **There is no global state.** So `needs` and the parameters tell the whole truth about effects, and an isolate can be thrown away after a trap.
5. **Effect-free functions are repeatable.** So examples, contracts, fuzzing, caching and compile-time constants all come from one property.
6. **Mutable arguments never overlap.** The safety rule is also what Clang needs to vectorise.
7. **Bodies are free to change and promises are not.** So an agent can work alone, and a person reviews only what matters.

### What it is for

| Fit | Programs | Why |
|---|---|---|
| Best | Parsers, compilers, file formats, codecs, command-line tools, libraries called from C, and code written by agents and reviewed by people | Clear inputs and outputs, data in arrays and stores, little hidden state |
| Good, from 0.3 on | Network services, data processing, firmware | Need tasks, and firmware needs the `core` profile, which is behind 1.0 |
| Poor | Kernels, allocators, garbage collectors, lock-free structures | They need raw pointers and shared slots, which the language forbids |
| Good, once libraries exist | Graphical interfaces with state in one place, events as data and a `view` function | Fits the memory model, and `hook` connects it to the window system. Text, accessibility and native views are large missing libraries |
| Poor | Interfaces built from widgets that point at each other; scripting, quick experiments, GPU and machine learning work | Shared objects do not fit; signatures cost typing; libraries do not exist |

## Evidence behind the design

Each claim below carries one of four labels, so a reader knows what to trust.

| Claim | Status | Basis |
|---|---|---|
| Block-scoped holds (`with`, nurseries, loops) prevent dangling references and data races, across pauses and in every interleaving | Proved for a core calculus | `proofs/Freeze.lean`, theorem `soundness`; standard Lean axioms only. `soundness_claimed` adds that taking a `mut` reference invalidates older views at once. Looped spawns are modelled with read captures only |
| Roots, `from` across nested and recursive calls, closures, `match` on disjoint parts and block exits never leave a dangling reference, with each function checked only against its own clause | Proved for a third core | `proofs/Roots.lean`, theorem `program_safe`. Sequential; a closure counts as the most its captures allow. A value is a list of references there, so that one built of others, a list, a `struct` or a variant such as `ok(s)`, holds all of them. That the checker does so is tested, not proved: it did not twice, see Holes closed |
| No dangling reference when the two are combined: nurseries inside functions that return references, tasks that call such functions, loops and spawning in loops, in every interleaving and stopped at any moment | Proved for the joined core | `proofs/Joined.lean`, theorem `program_safe`. `race_faults` shows a program the rules reject really going wrong. Not modelled: data races as such (`Freeze.lean` covers those), pauses inside a hold, locks, linear values, `defer`, early `return` |
| The same rules hold with temporaries, `defer`, early `return`, field places, accessor epilogues and `for` over iterators | Tested, not proved | `experiments/roots_fuzz.py`: 742,064 accepted programs, no dangling use. Switching off any one of 13 rules produces some |
| A coroutine and its caller's block can be checked apart | Proved for the same core, for one lent parameter and a block that moves nothing out of its surroundings | theorem `access_ok` |
| Linear values are consumed exactly once on every exit: success, `return`, failure and cancellation | Proved for a second core, with nested scopes, branches and loops | `proofs/Linear.lean`, theorem `function_ok`, and `arms_leave` for arms that leave with different values used up. Not modelled: linear parameters and results, `break`, `continue`, `catch`, task captures |
| The same with tasks: cleanup that waits, tasks that take values along or refer to them, failures, deadlines, nested nurseries and shielding, in every interleaving and cancelled at any moment. No value is used after it was consumed, no `defer` is skipped, and no task outlives its nursery | Proved for a fourth core | `proofs/Cancel.lean`, theorems `always`, `exactly_once`, `nursery_over` and `can_end`. Without shielding, without starting every task or without the wait, programs that it accepts go wrong. A drop on the paths that kept a value makes them agree and is accepted, unless it is linear or held: `arms_meet`, `held_stays`. Not modelled: values on their way into a call, `drain` over a container, channels, `par for`, locks, fixed slots, which error wins, traps and the five seconds |
| A call does nothing that its function's `needs` does not allow and fails with nothing that its `fails` does not allow, with `f` and `s.draw` filled in by what that call was given. It waits only if `needs` has `suspend` or an `await` | Proved for a fifth core; tested, not proved, for the rest | `proofs/Signs.lean`, theorem `honest`, over the trace of a run stopped at any moment. The core has 23 kinds of expression: closures, functions as values, `mut` parameters, type parameters, interface methods, `dyn`, unions, `catch` and early `return`. Without any one of 16 rules, a program goes wrong. Not modelled: contracts, traps, tasks, C, loops, `defer`, `iter fn` and `access fn`, constants, `io` standing for `io.term`, inferred type arguments, a named parameter that is assigned to or lent as `mut`, a `var` that holds one counting as it, and when a call that waits needs `alloc`. `tools/signs.py` compares runs of random programs with their signatures, most of these included, and `tools/core.py` compares the proved rules with the checker's |
| The same for tasks: a function that opens a nursery answers for the effects, the pauses and the failures of all that is spawned in it, also by tasks of tasks, in a `defer` and after a cancel, and a `spawn` into an outer nursery adds its failures there. A `within` fails with `timed_out` | Proved for a sixth core; tested, not proved, for the rest | `proofs/Tasks.lean`, theorems `honest` and `never_stuck`, over every step of every interleaving. The core has 18 kinds of expression: functions as values and as parameters, closures, variables that tasks set, nurseries in nurseries, `within`, `catch`, early `return`, `defer` and `errdefer`. Without any one of 13 rules, a program goes wrong. Not modelled: what `Signs.lean` has besides, channels, locks, `par for`, fixed slots, traps, loops and when something needs `alloc`. `tools/core.py --tasks` compares the proved rules with the checker's |
| `from` with a path of fields leaves only the named place held, and nothing wider is given back | Tested, not proved | `Roots.lean` knows only whole parameters. `tools/holes.py` makes functions with paths, holds what they lend and tries to reach it another way; each mistake planted in the checker is noticed |
| An arm of a `match` with no name that refers to the value holds nothing, and its copies are made before it begins | Tested, not proved | `Roots.lean` knows only a `match` that lends every part. `tools/holes.py` changes what was matched in such arms and compares what the names say, interpreted and compiled; each mistake planted in the checker, the interpreter and the C is noticed |
| Spawning from inside a `with` obeys the same rule | Tested, not proved | `experiments/freeze_fuzz.py`: 104,622 accepted programs, every interleaving, no violation; removing any one of four rules yields counterexamples |
| Polling a stop flag on every iteration of a loop that could be vector code is too slow | Measured | A tight sum runs 4.4× slower in cache and 2.3× slower on 64 MB; polling every 1,024 iterations costs about 7% in cache (Apple M2 Pro) |
| Four-byte append-only ids beat eight-byte handles on large data | Measured | 130 ms against 304 ms walking 4M nodes in random order |
| One C file per definition is too slow | Measured | 2,000 functions: 7.36 s one per file, 0.10 s at 250 per file (`-O0`, 8 parallel jobs) |
| A `hook` is safe whatever C does with its number: the state is never used after it is freed, never shared while it changes, and freed once | Proved for the protocol, for any number of threads and hooks; tested | `proofs/Hook.lean`, theorems `safe` and `safe_all`. `src/hook.h` says which line is which step. `tests/c/hooks.py` closes 120,000 hooks while six threads call them, also with old numbers, and runs clean under the address and thread sanitizers. Each of 33 planted mistakes is noticed. Not proved: the list of free slots and the memory order |
| Contracts with examples find as many bugs as Frama-C's prover does | Measured on 16 small functions, with the contracts translated to C by hand | 175 planted bugs: 170 found here; 156 by Frama-C's prover, and 171 when it is given the same examples (`experiments/framac`) |
| What runs in an isolate may trap at any moment, with tasks inside and around it, lose all that it made, begin again on another thread, and leave no dead reference behind | Proved for the joined core | `proofs/Joined.lean`, theorem `program_safe`, with `iso`. `writer_rejected` refuses one that changes what it was lent. `twice_accepted` is an `await isolate.run` that begins twice, and `meddler_rejected` a task that changes what is lent to it meanwhile. `proofs/Cancel.lean`, `away_ok`, does the same with cancels. Not modelled: the copy of the result, moved values, and the runtime that gives the memory back |
| Work in an isolate may ask its caller, by a function that runs as part of the caller while the work stands still, and may trap before and after each question. What that function made or changed stays, and no dead reference is left on either side | Proved for the joined core | `proofs/Joined.lean`, `asked_runs`, `outside_ok` and `spared`. `asks_accepted` changes a pool and has an isolate of its own in the function; `peeks_rejected` refuses work that may look at what the function changes, and `both_change_rejected` two such functions at the same time. Not modelled: the copies of question and answer, moved values, a cancel with its cleanup, and the change of heaps, which are tested |
| Mutexes are held by one at a time, show no value that a trap left half changed, and cannot deadlock | Proved for a model of its own; the code is tested | `proofs/Lock.lean`, theorems `exclusive`, `whole` and `no_deadlock`. See Mutexes for what is not in it |
| `needs` on private functions shows effects that public clauses miss | Measured on Go code | 19% to 69% of planted effects, across ten programs, depending on how dynamic calls are resolved (`experiments/effhide`) |
| A solver discharges most index, range and call obligations | Measured on Dafny | 654 programs with their hints removed: 92.5% of index checks, 97.6% of preconditions, 78.5% of postconditions (`experiments/dafny_rates.py`) |
| Checks can move to the edges of 1,024-iteration blocks without missing a trap | Proved for sums; tested for sums and array addition | `proofs/Blocks.lean`, theorems `block_ok` and `sizes_ok`; `experiments/perf/traps.c`: 6,000 cases, 2,997 of which trap, and no disagreement with a check on every operation |
| Speed close to C is reachable | Measured on compiler output for five kernels, and on hand-written C for ten | See Performance. `experiments/backend/run.out` and `experiments/perf/kernels.c`, Apple M2 Pro |
| Calling C costs what it costs in C, but in one place | Measured on hand-written C, and what a crash needs on compiler output, on a busy machine | 0.87 ns a call, the same as C calling C, and 0.59 ns when both are optimised together. Go's cgo took 23.6 ns (`experiments/ccall`, Apple M2 Pro). So that a crash can name the call, one that is the last act of a function that Clang does not open takes 0.3 ns more, 1.90 against 1.60; in a loop and in a function that Clang opens it is 0.94 with and without (`experiments/ccall/marks`) |
| Calling Wave from C costs nothing extra, and other languages can use the header | Measured on compiler output, on a busy machine | Two numbers: 0.91 ns a call against 0.89 ns for the same function in C, which looks for an overflow as well. Two structs: 3.60 against 3.54 ns (`experiments/export/cost.sh`, Apple M2 Pro). `tests/lib.py` calls libraries from C, C++ and Rust; a prototype was also called from Swift, Go, Python and Bun |
| Sequentially consistent atomics are cheap enough to be the only kind | Measured, uncontended | See Atomics. `experiments/atomics.c`, Apple M2 Pro |
| No data race between the items of a `par for` | Argued, and tested | The body is checked as a function that takes nothing along and changes nothing outside. `tests/reject/par_*.wave` are the ways around that were tried, and `tests/par.py` runs random programs under ThreadSanitizer. `Freeze.lean` covers the same rule for tasks |
| Tasks mean the same as state machines and as one thread per task | Tested on compiler output: both against the interpreter, on random programs and several orders, and against a model for part of them. Not proved | `tools/fuzz.py` and `tests/tasks/`, on simulated time. Iterators, `dyn` and function values that wait are only in the second. Real io is not compared |
| A program means the same in one file as in several, and nothing private is reached from another | Tested | By hand: programs of several files in `tests/run/`, those in `tests/reject/` that reach for what is private or not imported, and one whose files, imports and definitions are put in other orders. A tool that cut random programs into files is deleted, since no bug was known from it |
| No text crashes the compiler, and `fmt`, `--fix` and the offered fixes do what they say | Tested | `tools/mangle.py` damages the programs of this repository and gives them to every command. Nothing nests deeper than 1,000 levels |
| An export gives C what it says, and traps where C breaks what the header asks | Tested | By hand: `tests/lib.py` calls libraries from C, C++ and Rust, under the sanitizers, and its `mistakes` have to be noticed. One that wrote random exports is deleted, since no bug was known from it |
| Tasks add little to the cost of io | Measured on hand-written C | 1 to 8% on a round trip of up to 4 KB, next to the same by hand on libratev, which is inside the spread; 5 to 6 ns for a wait that another task ends (`experiments/async`, Apple M2 Pro) |
| Agents write this language as well as Rust or Go | Unknown | The evaluation in the last section decides it |

The grammar is also checked: every code block here parses with two parsers written separately, `tools/parse.py` and the compiler's own. A mid-size model wrote six of the programs in `examples/` from this spec alone, and all six parsed on its first attempt. The same exercise found that the language had no way to raise a failure.

A checker and an interpreter exist for 0.1, in `src/`. Each place that reports a type, hold or linear error was switched off in turn, and every time a test noticed. That shows the rules are tested. It does not show the checker has no holes: the proofs above are about core calculi, not about its Rust code. Comparing the rules of `proofs/Signs.lean` with the checker's, line by line, found eight holes, which are closed. `tools/core.py` has random programs judged by both, and found one more. The same comparison for `proofs/Tasks.lean`, by hand and at random, found none. Four rounds of adversarial review went into this text, before the checker existed.

## Memory model

Safety rests on one fact: a reference never outlives the construct that holds it. There is nothing for a lifetime to describe.

### Ownership

- Every value has one owner: a local, a field or a container slot.
- `let` binds an immutable local and `var` a mutable one. Shadowing is an error.
- A `let` of something inside another value, `let name = p.name` or `let s = v[0]`, names it where it is. Its owner can be read and not changed until the block ends. A `var` owns what it holds, so it takes `copy`. A whole variable is given with `move` or `copy`, because either could be meant.
- Assignment and `move` transfer ownership. The source is dead afterwards, tracked by definite initialisation inside the function.
- Types declared `copy` (scalars, ids, handles, small plain structs) duplicate on use. Everything else needs `copy x`.
- There are no partial moves. Destructure the whole value with `let pair(a, b) = move p`, or swap one field out with `replace(mut p.a, new)`.
- `swap_places(mut a, mut b)` lets two places of one type change what they hold, without a copy. As with every call, the two may not overlap (`E0312`): for two elements of one list there is `swap(mut v, i, j)`. It has a name of its own because no name stands for two functions with different arguments.
- `box[t]` is an owned heap value for recursive types. However deep boxes, lists, maps, pools and `dyn` values hang in each other, freeing them takes no stack and no memory: the way back is written into the blocks that are about to go.

### Argument modes

The mode is written in the signature and repeated at the call.

| Mode | Signature | Call | The callee may | The caller afterwards |
|---|---|---|---|---|
| Read | `x: t` | `f(x)` | Read `x` | Has `x` unchanged |
| Mutate | `x: mut t` | `f(mut x)` | Read and write in place, not consume | Sees the changes |
| Move | `x: move t` | `f(move x)` | Own `x` | Cannot use `x` |

### Second-class values

References, views (`str`, `slice[t]`), closures, iterators and lock guards are second-class. One rule covers them all: they may be passed down and bound to a name, but never stored in a field, placed in a container, used as a type argument, reassigned, captured by `move`, or sent to another isolate. A function type may not return one. A value that holds a view is a view, however it was built and whether or not its type was written: a list written in place, such as `[name, rest]`, the result of `catch` on a call that lends a view, and `ok` of one. `array[t, n]` and `result[t, e]` alone may be written with a view for `t`, and such a value has every rule of a view: nothing stores it, no function gives it back, and no `move` closure takes it. Besides these, only `some`, written where a C function takes a view that may be absent, puts a view into a container, and it lasts as long as the call. A structure that must remember a piece of text stores a `span { start, len }`. The one exception is a constant, whose texts are literals and whose files lie in the program, so that they live as long as it does (see Compile-time evaluation).

### The hold rule

Every second-class value has roots: the variables it may refer into. Whatever construct receives the value holds its roots for as long as that construct lasts. While a read hold lasts, the held variable can be read but not mutated or moved. While a `mut` hold lasts, it cannot be touched at all.

| Receiver | Holds until |
|---|---|
| A call argument | The call returns |
| `with r = … { }` | The block ends |
| `for x in … { }`, `for await x in … { }` | The loop ends |
| `match x { }`, whose patterns bind references into `x` | The match ends |
| `let r = …` | The enclosing block ends |
| `return`, or a function's final value | The caller's receiver ends, through `from` |
| A task's captures in `spawn` | The nursery ends |

Roots follow from the expression's shape:

- Between the brackets of what can be sliced a range may leave out one end: `v[a..]` goes to the end and `v[..b]` begins at the start, and `v` is worked out once. A range anywhere else has both its ends.
- A place, a slice `s[a..b]` or a converted `string` has the root of its variable. So `let name = p.name` and `let s: str = text` name what is there, without a copy.
- A call has the roots of the arguments named in its `from` clause, or of the places in them that it names, held in the mode of its result: `mut` only for a result that is `-> mut`. A call to an `access fn` or `iter fn` has the roots of all its arguments, each in its own mode, because its body is still running.
- A closure has the roots of its captures.
- A block, `if`, `match` or `catch` has the roots of every arm.

Three rules finish the picture.

- When a second-class value leaves the block that binds its name, the name is replaced by its own roots. So `let a = trim(s)` followed by a final `a` returns a view of `s`.
- A value may not leave a block that declares one of its roots.
- A temporary lives until the outermost receiver in its statement ends. `let` and `return` may not receive a value rooted in one.

So `append(mut s, trim(s))` is an error because `s` is held twice, and `for word, n in tally(src)` is fine. The check walks the expression and its enclosing scopes, and infers nothing across functions. Distinct fields of one struct are disjoint. Two indexes into one container are not.

### Evaluation order

1. All value operands, including index expressions and the right side of an assignment, are evaluated left to right. An operand whose value is second-class holds its roots from the moment it is evaluated. So does what a call lends in front of an index: `row(v)[clear_all(mut v)]` is refused. The arguments of a call are worked out from left to right, and each is worth what it was at its turn: what is copied anyway is a copy, and what is lent stays lent until the call. A later argument may read it, as in `push(mut v, len(v))`, and may not change it, so `f(x, bump(mut x))` is refused (`E0312`).
2. Then places are resolved left to right. Bounds, stale-handle and moved-value checks happen here.
3. Then the remaining holds begin and the call or assignment runs.

Once an operand has moved or produced a linear value, no later operand of that expression may contain `try`, `await` or a statement that leaves. Otherwise the value would be lost between its old owner and the callee.

4. `a <= x < b` is `a <= x and x < b` with `x` worked out once: `a`, then `x`, then `b`, and `b` only where the first comparison holds. Only two comparisons chain, and both go one way, with `<` or `<=`, or with `>` or `>=`. Any other row of them is refused (`E0002`).

So `v[0] = take_all(mut v)` traps, since the bounds check sees what `take_all` left.

### Returned references

A function may return a reference if it names the parameters the reference comes from, or places inside them. The caller's `let` then holds those to the end of its block.

```lang
fn trim(s: str) -> str from s {
    let a = skip_spaces(s)
    s[a..end_of_text(s)]
}

fn entry(m: mut map[string, u32], key: str, init: u32) -> mut u32 from m needs { alloc } {
    let i = find_or_insert(mut m, key, init)
    mut m.slots[i].value
}

fn tally_line(counts: mut map[string, u32], line: str) needs { alloc } {
    let word = trim(line)
    with mut n = entry(mut counts, word, 0) { n += 1 }
}
```

- `from` is always written, and may name several read or `mut` parameters: `from a, b` holds both. It may not name a `move` parameter, which dies with the call.
- `from const` says that the result lives as long as the program, so the caller holds nothing for it: `fn word(k: kind) -> str from const { match k { a => "one", b => "two" } }`. What may be given is a literal, a constant or a part of one, and what another `from const` function gives. Anything that leads back to a parameter, to a local of the function or to a value without a name is refused (`E0306`). A small value that is copied is no reference, so under `from const` as under `from a` it may be computed. A table of texts is returned by no function, as before (see Compile-time evaluation).
- `const` stands alone and takes no `mut`. `from a, const` is refused (`E0306`): what comes from `a` may be a literal as it is. An `access fn` and an `iter fn` lend while their body runs, so neither takes it.
- A read-only result leaves its source readable, even one passed by `mut`: after `let w = word(mut r)`, `len(r.text)` is fine and `skip(mut r)` is not. The function that changed `r` is over, and nothing can change through `w`. The shared types, which do change through a read reference, lend what they hold only in a `lock` block.
- `from` may also name a place inside a parameter, by a path of fields: `fn text_at(p: parser, i: i64) -> str from p.tree.src`. Then only that place is held, by the rules for disjoint parts, so `p.i += 1` is fine while the text is in use, and changing, moving or lending as `mut` `p`, `p.tree` or `p.tree.src` is not. A path has no index and no call (`E0002`), and goes through the fields of structs, also of one in a `box` (`E0117`). Several may each be a path, as in `from p.a, p.b`.
- What a function gives back lies in the place that `from` names, and nowhere wider (`E0306`). Where it passes on what another function gave, the two paths are put together: `inner(p.tree)` with `from t.src` gives `p.tree.src`. That holds where the argument is a place, such as a variable, a field of it or a `let` that names one. What a call gave, passed straight on, lies only somewhere in what it came from, and no path is added. The same holds for a `let` of a range, whose items are counted anew.
- On a `pub` function, and on a method of a `pub` interface and its `impl`, each field on the path is one that callers can see, so that no private field becomes a promise (`E0305`).
- A method in an `impl` may promise what its interface does or less: each place it names is one that the interface names, or lies in one (`E0108`). `from const` names no place, so it may stand where the interface says `from x`, and not the other way round.
- The result of an `access fn` or `iter fn` is lent while its body runs, so a caller holds all of its arguments as before. A path says there what it may yield.
- The path is part of the signature: `spec.lock` and `context` show it.
- The body is checked against its own clause. The caller sees only the clause.
- `-> mut t? from m` may return nothing: the body ends in `some(mut place)` or `none`, and the caller opens it with `with … else`, and in no other way. An `else` block runs with no hold. It is always written, as `else { }` if nothing happens there. A `with` without one says that the place is there: with a stale handle, or a `pair` that is one element twice, it traps.
- `-> t? from m` is the same for reading, and its place may be a view: `string.view(data) -> str? from data` shows bytes as text where they lie, and is absent if they are no UTF-8, as where a part begins or ends within a character. In `with s = string.view(b[2..9]) { … } else { … }` the bytes stay held for as long as there is `s`, or anything made of it, so nothing can change what was checked. To keep the text, copy it, or call `string.from_bytes`, which gives a `string`.
- Holds last while deferred statements run. A `defer` is checked at every exit where it runs, so it cannot change what a returned reference points into.
- A plain function may not return a `mut` reference to a field named in an invariant. That takes an `access fn`.

### Accessors and iterators

An `access fn` is a returned reference with an epilogue. It yields exactly once on each successful path, or with a `t?` result may `return none` instead, which skips the epilogue. A yield lends the place to the caller's block. When that block ends, the rest of the body runs.

```lang
access fn balance(a: mut account) -> mut i64 from a {
    yield mut a.balance
    a.version += 1
}
```

- The epilogue always runs when the block ends, including by `return`, `break`, `try` or cancellation. It may not fail or suspend. Type invariants are checked after it.
- An `iter fn` yields any number of times and drives a `for` loop. Leaving the loop early ends the iterator at its `yield`, and its `defer`s run. Those may not fail or suspend.
- A reference from an iterator with a `mut` parameter may not leave its loop, or the block that declares it. The iterator's `defer`s may still change what it points into.
- An `iter fn` may not take a linear value by `move`, since it may never be stepped. Stepping needs every effect of the `iter fn`.
- The result of an `access fn`, of `lock` or of `reserve` can be opened only by `with`. No reference derived from it may leave that block, even by `return`.
- `yield` is not allowed inside a `lock` or `nursery` block, or in the body of a `par for`. The caller's block would run with the lock held, in the wrong cancellation scope or on another thread.

```lang
iter fn nodes(t: store[node_id, node], root: node_id) -> node from t needs { alloc } {
    var todo: vec[node_id] = [root]
    while len(todo) > 0 {
        let at = pop(mut todo)
        yield t[at]
        for c in t[at].children { push(mut todo, c) }
    }
}
```

### Two elements of one container

`pair(mut v, i, j)` lends two elements. The `else` branch runs when they are the same element, which valid data can produce, such as a one-element ring. Without `else`, that case traps. A stale handle passed to `pair` always traps, so `else` has one meaning.

```lang
fn unlink(p: mut pool[link], prev: handle[link], next: handle[link]) {
    with mut a, mut b = pair(mut p, prev, next) {
        a.next = next
        b.prev = prev
    } else {
        p[prev].next = prev
        p[prev].prev = prev
    }
}
```

`split(mut v, k)` lends the two halves of a slice, and `chunks(mut v, k)` iterates over disjoint pieces.

A `for` over a `vec`, `slice`, `array` or `buf`, and over what `chunks` or `words` gives, may name the place of each item in front of it: `for i, mut x in v`. The place is an `i64` that counts from 0, and nothing changes it. It works the same in a `par for`, so an item can find what belongs to it in another list. A map binds key and value, a range gives the number itself, an `iter fn` yields its own number if it has one, and an item that `move` takes out of its list has no place any more.

### Stores, pools and ids

Graphs, trees and shared structures live in one of two containers.

| | `store[k, t]` | `pool[t]` |
|---|---|---|
| Removal | Never; the whole store is freed at once | Yes |
| Reference | `k`, a 4-byte id type declared `type node_id = id` | `handle[t]`, 8 bytes: 32-bit index, 32-bit generation |
| Can go stale | No | Yes: indexing traps, `with … else` handles it |
| Wrong container | A compile error when the id types differ | Not detected. It can name a wrong element of the right type, or trap. Behaviour is the same on every run |
| Use for | Syntax trees, IRs, request data, anything built then dropped | Long-lived objects that come and go |

`store` is the default, and it is also the language's arena. `option[handle[t]]` and `option` of an id use spare bit patterns and take no extra space. A slot whose generation is exhausted is retired.

```lang
type node_id = id
type node = struct { name: string, children: vec[node_id] }

fn build() -> store[node_id, node] needs { alloc } {
    var t = store.new[node_id, node]()
    let leaf = add(mut t, node(name: "leaf", children: []))
    let root = add(mut t, node(name: "root", children: []))
    push(mut t[root].children, leaf)
    t
}
```

### What traps

A trap is a detected bug: an index out of bounds, integer overflow, division by zero, a stale handle without `else`, a lossy checked conversion, a failed contract, overlapping places without `else`, memory or stack exhaustion, a deadlock, or cleanup that overruns its deadline.

The stack holds 10,000 calls and no more than 1 GiB. Another number of calls, at most 1,000,000, stands in `wave.toml` as `calls = 50_000` under `[package]` of the program's own package; what a dependency says there does not count, and a file without `wave.toml` has 10,000. It holds alike interpreted, compiled, on helper threads and in isolates, and the trap for so many calls names the setting. The limit in bytes does not move with it, so calls with large frames fill the stack sooner, and no more memory is reserved: only what the calls have touched is real. The values and the own calls of the interpreter are larger, so there it may be full sooner than in the compiled program. Each example, test and constant that `check` runs may hold 512 MiB, and the variable `WAVE_MEMORY` gives another number of MiB.

A shift by the width of the type or more also traps, and so does dividing the smallest integer by -1.

Only overflow in `+`, `-` and `*` may trap late, so that a loop can run as vector code with one check per block. The arithmetic wraps in the meantime.

- A delay never crosses a loop exit, a call, an effect or 1,024 iterations, and a wrapped value never chooses an address or a branch.
- A wrapped value may be stored only in memory the loop holds mutably. No other code can read it before the check, and nothing in the isolate runs after a trap.
- A block that went wrong runs again from its start with every check, so the trap is the one that the interpreter reports: the first, with its place and its operands. What the first run left in variables is forgotten, and it wrote to no list that the block reads.

## Types and generics

The type system has structs, tagged enums and generics with interface bounds. Three things depend on context, the type of an integer literal, that of a list and a bare name in a pattern, and each has one meaning or is an error.

### Data types

- Primitives: `bool`, `unit`, `i8` to `i64`, `u8` to `u64`, `f32`, `f64`.
- Lengths and indexes are `i64` on every target. There is no pointer-sized integer, so `len(v) - 1` is -1 on an empty vector, and the interpreter agrees with a 32-bit device. The compiler narrows where it can prove the range.
- There is no null. Absence is `option[t]`, and a stored outcome is `result[t, e]`.
- `array[t, n]` is inline and needs no heap.
- A list in brackets, `[a, b]`, is an `array`. Where a `vec` is wanted it is that `vec`: `fn names() -> vec[string] needs { alloc } { ["a", "b"] }`. It takes each part over, allocates once for exactly as many, and needs `alloc`. `[]` is the empty one. So it is for a parameter `vec[t]` whose `t` the call is still to work out: `fn one[t](a: vec[t])` is called as `one([1])`. A parameter that is a `slice` wants no `vec`, so `sum([1, 2])` stays off the heap. A variable has no type but its value's, so a list that goes on to be a `vec` says so where it is made, `var v: vec[job] = [a, b]`, and where it does not the error offers that.
- `none` and `[]` do not say of what they are. As arguments they learn it from the others, wherever they stand: `unwrap_or(none, 3)`.
- Fields are private to the module unless `pub`: another file can neither read nor change them, nor build the struct or take it apart, for which all of its fields are needed (`E0127`).
- Values are built with named fields, `node(name: "a", children: c)`. It reads as a call, so no brace is ever ambiguous. The names stay where there is only one field, `ordered.down(value: x)`: a field that is added later then breaks no line in silence, and whoever reads `celsius(x)` need not ask whether it converts, checks or wraps. `check --fix` writes a name that is missing.
- Equality, hashing, ordering and printing come from an explicit `derives eq, hash, order, show`. Only for printing may a type say itself how it is done, with an `impl show`.
- Integers are written in decimal, hex (`0xff`) or binary (`0b1010`), with `_` allowed between two digits. Nowhere else: `5_`, `0x_1`, `1__0` and `1.5_0` are refused (`E0002`).
- A number with a fraction or an exponent is an `f64` unless an `f32` is wanted, and stands for the nearest that the type has. It is refused where that would be infinity, or zero although a digit of it is not (`E0106`): `1e999` and `1e-999`, and `1e60` as an `f32`.
- Integers trap on overflow. Wrapping arithmetic is `+%`, `-%`, `*%`.
- Floating point is strict IEEE with no fused operations, and the compiler never reorders a written loop. The library's `sum` and `dot` add in eight fixed lanes, so they vectorise and still return the same bits on every chip. NaNs are canonicalised when their bits are observed, by `math.bits`, and `min` and `max` place NaN after every number, whatever its sign. Floats do not derive `eq`, `hash` or `order`; an `ordered.float` does.
- `checked_add(a, b)`, `checked_sub` and `checked_mul` return an `option`. Use them on numbers that come from outside, where overflow is bad input and not a bug.
- `i64(x)` is a checked conversion; `trunc[u8](x)` discards bits on purpose.
- `string` is owned UTF-8 text and `str` a view of it. A literal is a `string` that owns nothing.
- `blob` is immutable shared bytes counted by the runtime. It is the only shared ownership. `blob.new(data)` copies the bytes in, `bytes(b)` lends them as a `slice[u8]`, and `len(b)` counts them.

### Every implicit action

Eight things happen without being written. There are no others.

1. Owned memory is freed when its owner leaves scope.
2. `copy` types duplicate on use.
3. `string` passes where `str` is expected, and `vec` where `slice` is expected.
4. `try` widens an error into a declared union that contains it.
5. `"{x}"` calls `show` on `x`, which needs `alloc` and can do nothing else but trap. Between the braces stands any value, with strings and braces of its own. It may not begin with a quote, because `"{" + x + "}"` means two braces. For text full of braces there is raw text, `r#"…"#`.
6. Integer literals and lists in brackets take the type their context requires. In `1 << n` that is what the result is used as, never the type of `n`, and `i64` where nothing asks for another. In a call it waits for the other arguments, wherever it stands: with `w: u64`, `max(1, w)` compares two `u64`.
7. `box[t]` passes where `t` is read or mutated. What takes a `t` apart, `match` or `let`, looks into the box too, and `match move b` or `let pair(x, y) = move b` ends the box.
8. `string` passes to C as `cstr`.

### Pattern matching

`match x` reads, `match mut x` lends mutable parts, and `match move x` consumes. A `match` on a fresh value, one that no variable holds and that refers to nothing, consumes it: `match f() { some(x) => x, none => "" }` gives away the text that `f` made, and what is `linear` inside must be used up. What a function lends with `from`, and what holds a view, is not fresh, and nor is a constant or a part of a value. Copy fields bind by value: a name of a `copy` type with no array in it gets its own copy before the arm begins, unless the `match` is `mut`. A `match` holds what it matches only in an arm with a name that refers to it. An arm with `_` and copies alone holds nothing, so it may change what was matched, and its names keep what was there. One name that refers holds the whole value, since a hold follows fields and not what a variant carries. A pattern takes variants apart; a struct is taken apart by `let p(a, b) = …`. Matches are exhaustive, and `1 | 2 =>` lists alternatives that bind the same names. A bare pattern name that is a variant of the matched type matches that variant. One that equals a constant, or a variant of another type, is an error, because it would silently match everything.

`if v is p { … }` asks one pattern as a condition, and the names that `p` binds are there in the first block. What follows `else` binds nothing, so it holds nothing. It is `match v { p => { … }, _ => { … } }`, with what follows `else` in the second arm, so all that holds for a `match` holds for it: `if mut v is some(x)` lends mutable parts, `if move v is some(x)` consumes, and a fresh value is consumed. There is one pattern, without `|`, and one that every value matches is an error (`E0112`). `is` stands nowhere else, and is an ordinary name everywhere else.

A loop does the same: `for x in v` reads, `for mut x in v` lends each item to be changed, and `for x in move v` takes `v` and owns each `x`, which it may give away, also where `v` is a call that makes the list. `for mut x in move v` may also change it. What a `break`, a `return` or a failure leaves in `v` is dropped there. Only a `vec` gives its items away like this. For `buf`, `array`, `store` and `pool` there is `drain`, and so there is for a `vec` of linear values, because a loop may end before the last (`E0402`). A `par for` always lends.

A variant may be written with its enum in front, as a value and as a pattern: `net_err.denied`, `net_err.io_failed(n)`. That is always allowed and never needed, except where several enums of a union have a variant of that name. There the bare name is an error:

```lang
fn kind(n: i64) -> str {
    reach(n) catch e {
        return match e {
            fs_err.denied => "file",
            net_err.denied => "connection",
            _ => "other",
        }
    }
    "none"
}

fn reach(n: i64) fails fs_err | net_err {
    if n > 0 { fail net_err.denied }
}
```

- Outside a union the type that is wanted or matched decides, so the bare name is enough. `wave fmt` keeps the form that was written.
- `match` names what it does not cover in the same way, with the enum in front where names clash.
- `x.denied` is an error where `x` is an enum with that variant and also a variable, a type parameter or a module with a function `denied`. In a pattern only a type can stand there, so a variable or a module does not disturb it.
- **What a file calls so goes first.** A function, a constant or a struct of a file wins over a variant of the same name of an enum from elsewhere, the library's included, also where that enum is wanted: beside a function `refused` of your own, `fail refused` means the function and does not fit, and the variant is `net_err.refused`. So an enum may gain a variant and no program changes its meaning. A pattern names only variants, so there the bare name stays the variant.
- Beside an enum of the same file such a function or constant is refused where the second of them is defined (`E0102`). A struct may share the name of a variant, as in `circle(circle)`, and the wanted type decides.
- `option` and `result` are built with `some`, `none`, `ok` and `err` alone, so nothing else that is called or stands as a value has one of these names, or that of a type of numbers (`E0102`).

```lang
type tree = enum { leaf(string), branch(box[tree], box[tree]) }

fn depth(t: tree) -> i64
    example depth(leaf("x")) == 1
{
    match t {
        leaf(_) => 1,
        branch(l, r) => 1 + max(depth(l), depth(r)),
    }
}
```

### Building optional values

`some(x)` and `none` build an `option`; `ok(x)` and `err(e)` build a `result`. A temporary takes no `move`, whether it is given to a function, bound by a `let` or matched, because nobody else has it. `and` and `or` stop at the first operand that decides.

### Names and calls

- There are no methods, overloads, default arguments, variadics or macros. `lock`, `irq` and `isolate.run` take a varying number of arguments, and `isolate.outside` stands only among those of `isolate.run`. They are built-in forms, not functions a program can define.
- `push(mut v, x)` is looked up in the namespace of the first argument's type and in the current module. If both define it, the one whose first parameter takes that type is meant. If both do, the call is an error, so a dependency can never capture a local name.
- Only a type's own module adds to its namespace.
- Every non-unit result is used, or discarded with `_ = f()`. Where the value may say that something failed, which is a `bool`, an `option`, a `result` and whatever C gives back, or hold an item that `poll` took, the error offers no edit. It says how to look at the value, and names `_ =` last.

### Generics and interfaces

- A generic body is checked once against its bounds: `fn sort[t: order](v: mut slice[t])`.
- A parameter may have several bounds, `[k: hash + eq]`, or be a whole number, `[n: int]`, for a type such as `array[t, n]`. Types take one as well: `type digest[n: int] = struct { bytes: array[u8, n] }`. A `digest[32]` and a `digest[20]` are two types. In brackets stands the number itself or such a parameter, never a constant or a variable (`E0101`), and a number is no type nor a type a number (`E0103`).
- `impl[v: show] show for table[v]` implements an interface for a generic type. Interfaces themselves take no parameters. What an `impl` is for is a type with a name, never a function type or a type parameter alone (`E0108`).
- An interface is implemented once, in the module of the type or of the interface. Anywhere else it is `E0128`.
- A type or function with type parameters does not come back to itself with a type argument that has grown, as `type big[t]` would if it held a `box[big[vec[t]]]`. Each step would need code of its own, for ever larger types without end, so this is refused with `E0126`. It may come back with other type arguments that do not grow.
- A type is made of at most 256 types, all counted, and a value of it takes at most 16 MiB (`E0104`). Every value may lie on the stack, so more goes into a `vec`. A program needs at most 10,000 copies of its generic functions, one for each choice of types (`E0126`). That also ends a circle that `E0126` cannot see, because a type parameter hides which method is called.
- A type parameter excludes linear types unless declared `[t: any]`, and never accepts second-class types.
- `dyn[shape]` is an owned box plus a method table, built with `dyn[shape](x)`, which needs `alloc`. The boxed type may not be linear. A call needs the effects that the interface declares. Such a type implements no other interface.

### How a value looks

`"{x}"` shows a value by its parts where its type `derives show`: `point(x: 1, y: 2)`. A text that is a part stands in quotes, as in `note(from: "eve", body: "a\nb")`, so that one from a stranger can forge no line and no part. Written as escapes are `"`, `\`, the ends of lines, tabs and all other control signs, blanks that are no plain one, and signs that nobody sees or that turn the direction of a text: `\n`, `\r`, `\t`, `\"`, `\\` and `\u{1b}`, the characters for which `text.is_unseen` holds. A text by itself, also in a `box`, is as it is. What an own `show` appends is as it wrote it. A type of another file has its module in front, `shapes.point(x: 1, y: 2)`, and so it has in every file, its own included. A type of the program may say something else instead, through the one interface of the library that takes an `impl`:

```lang
interface show {
    fn show(x: self, out: mut string) needs { alloc }
}
```

```lang
type celsius = struct { tenths: i64 }

impl show for celsius {
    fn show(x: celsius, out: mut string) needs { alloc } { append(mut out, "{x.tenths / 10}.{x.tenths % 10} °C") }
}

type day = struct { name: string, high: celsius } derives show

test "a type says how it looks" {
    let d = day(name: "Monday", high: celsius(tenths: 215))
    assert "{d}" == "day(name: Monday, high: 21.5 °C)"
}
```

- `out` is empty at the start, and what it holds at the end is the text of `x`. So a `show` that cuts, replaces or reads `out` meets only what it wrote itself, and never the text around it.
- It is an interface like any other: no effect but `alloc`, no failure, no pause, and `x` is only read. Whoever writes `"{x}"` declares `alloc`, and that is all that can happen besides a trap.
- A derived `show` uses that of its parts, in structs, enums, options, results, lists, boxes and unions of errors. So does `[t: show]`, which a type with either kind meets. A type has one or the other, not both.
- Only a type that the program declares may have its own, an id and a `linear` type too. One that holds a shared type may not: `notify` needs no effect, so showing such a value could change something that others see.
- Only braces call it. Nobody writes `show(x, mut out)`, since that `out` might not be empty; in a `show`, `append(mut out, "{x.part}")` does the same and copies nothing twice. For the same reason `t.show` stands in no clause, and there is no `dyn[show]`. An interface whose values are shown through a `dyn` has a method for that.
- The message of an assertion or contract that fails, and `dbg`, show values by their parts, whatever their types say. No code of the program runs in between, so a broken `show` can neither hide a failure nor put another in its place.
- One that shows itself for ever fills the stack and traps like any recursion.

### Functions as values

| Type | May capture | May be called | May be stored |
|---|---|---|---|
| `fnptr(t) -> u` | Nothing | Freely | Yes |
| `fn(t) -> u` | By read | Freely, also from several tasks | No |
| `mut fn(t) -> u` | By `mut` | One call at a time; passed as `mut` | No |
| `move fn(t) -> u` | By move | Exactly once on every path; it is linear | No |

Where a `mut fn` is wanted, one that changes nothing goes too, and without `mut`: a function by its name, an `fnptr` or a `fn`. So does a closure that is written there, whose `[mut total]` says it. A `mut fn` that has a name needs its `mut` (`E0210`).

A function goes wherever the type allows what it needs and fails with, or more: as an argument, and just so into a field, a list, an option or a constant. So functions that need different things stand in one table.

Where a type says that the function may fail or pause, one that does not goes too. Where that type is a `fnptr`, it has to be named right there: an `fnptr` in a variable, a field or a result holds nothing but which function it is, so it goes only to a `fnptr` that fails with the same errors and may pause if it may (`E0110`). As a `fn` it goes anywhere.

An `if`, a `match`, a `with … else` or a `catch` may choose among functions of different rows of this table, in any order. The whole then has the type of the lowest row among them, and does what any of them may do. Only a closure needs its type first: from outside, or from a side before it.

Mutated and moved captures are listed: `fn[mut total](x: u32) { total += x }`. A closure's result type comes from the function type it is passed to. Where that leaves it open, as `fn() -> t` does, the first `return` decides it, or else the final value.

**What says no `needs` needs nothing**, a function type too, wherever it stands: in a field, a list, a `box`, a result, a variable, a constant, the parameter of a closure, or a parameter of another function type. The one exception is a parameter of a named function that is itself a function and that the function's own clause names, as in `needs { f }`: that one may need what it likes. A `fnptr` that a C function takes says no `needs` either (`E0803`), and whoever passes a function there needs what that function needs.

`needs` right behind a function type that a function returns belongs to that type: in `fn pick() -> fnptr() needs { alloc }` the function itself needs nothing.

### Linear types

A `linear` value must be consumed on every path, and so in every arm of an `if` or `match`. Files, sockets and transactions are linear.

- Reading a part of a new value, as in `open_it().size`, drops the rest, so a linear one needs a name first.
- A struct or enum that holds a linear value must be declared `linear` itself, so a new private field can never change what callers must do. A generic type is linear when its argument is, which the caller wrote: `option[fs.file]`, `vec[fs.file]`.
- Assigning over a linear value is an error.
- `drain(move c, f)` empties a container of linear values, and `f` takes each by `move`. It may change what it captures, so `drain(move a, fn[mut b](x: move t) { push(mut b, move x) })` puts all of `a` into `b`. `f` may not fail, and the whole drain is shielded from cancellation.
- Error types may not be linear, because a nursery keeps one of several errors.
- Every type with a linear value names its consumers in `facts`, so a diagnostic can list them.

## Effects

An effect is a permission. The set is closed, has fourteen names, and is checked by inclusion.

| Effect | A function needs it to |
|---|---|
| `alloc` | Allocate heap memory |
| `suspend` | Pause at an `await`, and be cancelled there |
| `par` | Use other cores with `par for`, or touch an atomic |
| `lock` | Take a mutex |
| `io.fs.read`, `io.fs.write` | Open or examine what a path names; create, replace or delete it |
| `io.net.connect`, `io.net.listen` | Open connections; listen for them and accept them |
| `io.clock`, `io.rand`, `io.env`, `io.term`, `io.proc` | Time, system randomness, environment, terminal, other processes |
| `ffi` | Call a function from an ffi package |

A prefix covers its members: `io.fs` means both file effects. Failure is separate and written `fails e`, because a caller can handle a failure but cannot hand back an authority.

What is already open is a permission in itself. Whoever is given a `fs.file`, a `fs.temp_file`, a `fs.appended` or a `net.conn` may read, write and close it with `suspend` alone, and `alloc` where the result needs memory. The parameter shows it, and only the library can make one. A function that takes a path keeps its effect: `open`, `create_temp`, `persist`, `open_append`, `size`, `facts`, `facts_behind`, `real_path`, `list`, `make_directory`, `remove`, `remove_directory` and `rename`.

### Rules

- A function says in `needs { … }` what it needs, public or private, and one that needs nothing has no clause. `fmt` removes an empty one, unless it says something: on a parameter that the clause names, and on a result type in front of another `needs` or `fails`. A private clause is where a new effect shows up when the public callers already hold it.
- A body's effects must be a subset of its declaration.
- A function that calls a parameter names it: `needs { f }`. A generic function names an interface method the same way: `needs { s.get }`. An in-memory implementation then costs its callers nothing. Where the type of `f` has a `needs` of its own, that is its limit: `answer: fnptr(request) -> reply needs { suspend, io, alloc }` with `needs { await answer }` refuses a function that needs more, such as one that gets to C, and costs a caller only what the one it gives needs. Whether it may pause is then up to the limit, since a pointer is called in one way whatever it leads to, so `suspend` stands beside it. Under a limit without `suspend`, `f` is called without `await`. Without the name in the clause the whole limit counts. In an isolate and in the items of a `par for` the limit is judged. After `let g = f`, calling `g` counts as `f`. `s.get` stands for what the method does by itself. A function that it is given counts where it is given, whatever `s` is, and so does an error of a type that the call decides.
- A parameter that a clause names and that may be changed, `move` or `mut`, takes where it changes what a variable that holds it takes: what was got from it, or a function that does no more than that, and so it is where it is lent as `mut`. A caller is charged for what it gave, so nothing else may run under that name.
- A name in `needs` or `fails` has one meaning. A function or type parameter that is called like an effect cannot stand there, and neither can a function and a type parameter of one name. `s.get` means nothing where two interfaces of `s` have a `get`, and where none has: a clause names only methods that a bound of `s` has.
- What is passed in may not pause, unless the function says `needs { await f }`. It then calls `await f(x)`, and its own callers write `await` only when what they pass can pause. `fails f` does the same for failure and `try`.
- A method is named as its interface declares it: `needs { await s.get }` if `get` may pause, `needs { s.get }` if not.
- Interface methods carry effect sets. An implementation may declare less, never more. What it is given is another matter: callers go by the interface, so an implementation says `await f` and `fails f` where the interface does. It also names a plain function parameter in `needs` where the interface does: without the name that parameter needs nothing, so it has another type than the interface gives it. A function parameter with a limit is the other way round: it is named only where the interface names it. What the method needs would else depend on a parameter that the interface does not name, so it is not simply less than what stands there.

```lang
fn each[t](v: slice[t], f: fn(t)) fails f needs { await f } {
    for x in v { try await f(x) }
}

fn lookup[s: kv](db: s, key: str) -> option[blob] fails s.get needs { await s.get } {
    try await get(db, key)
}
```

### What an effect-free function guarantees

A function whose set is a subset of `{ alloc }`, and which is given no shared type, directly, inside a value or through a capture, returns the same result for the same arguments on every target, or traps. Exhaustion depends on the machine and is excluded. This is what makes caching, `example` and fuzzing sound.

`dbg(x)` prints without an effect and is rejected by release builds. It is the only exception.

### Authority

Effects are declared by the author and granted by someone else.

- The manifest sets a ceiling for the program and for each dependency. A dependency that exceeds its ceiling fails the build.
- The lockfile records every dependency's public effects, and whether it answers for its C. They change with its version only, and that only once somebody accepts what `wave update` shows.
- Not built yet: Grants narrow authority at run time: `io.fs.read = ["./data"]`, `io.net.connect = ["api.example.com:443"]`. The runtime checks them wherever a path or an address is used, and not again for what is open. C code called through `ffi` is not covered.
- No tool adds an effect to a signature automatically.

### Profiles

A profile is the effect set `main` may declare.

| Profile | Allows | Runtime provides |
|---|---|---|
| `core` | `suspend`, `ffi`, `io.clock`, `par` for atomics | Arrays, fixed nurseries and channels, one executor, a board timer, interrupt binding, a trap hook |
| `heap` | `core` and `alloc` | `vec`, `map`, `store`, `pool`, `string`, `box`, `dyn`, `blob`, isolates |
| `os` | Everything | Threads, mutexes, files, sockets, terminal, clock, processes |

Containers also offer `try_push` and similar, which fail with `out_of_memory` instead of trapping. The trap for running out of memory names no line in a compiled program, because telling every allocation where it stands would cost all of them.

## Errors, traps and cleanup

There are three ways out of a function besides returning. A failure is expected and handled by the caller. A cancellation ends a task from outside. A trap is a bug and ends the isolate it is in, or else the program.

### Failure

- `fails e` declares it, where `e` is a type or a union such as `fs_err | parse_err`. A generic type is in a union once: what may fail with `bad[i64]` and with `bad[string]` is refused where the two would meet. A type parameter `e` may stand for any error, so where `e | bad[i64]` is matched no pattern names `bad`, and `_` is there for `e`. So it is for a struct or a number in a union, since no pattern names one there.
- Two errors of a union are equal only if their types are too. In an order, errors of different types go by the names of the types, and by the modules in front of them only where two have one name. So the order stays when a type moves to another file.
- A failure ends a `test`: `try f()` in one, or `fail x`, makes it a failed test, which shows the error and the line. An error without `show` is told by the name of its type. No `defer` runs then, as after an `assert`.
- `main` cannot fail, since nothing calls it that could handle it. So what may fail goes into a function that `fails`, and `main` handles that once: `await serve() catch e { term.print("{e}") }`.
- An `option` is no failure, and `try` does not open it. Where there is nothing to go on with, an arm leaves: `let at = match find(line, " ") { some(i) => i, none => continue }`, or `return`, `break` or `fail no_date`.
- `fail x` ends the function with the failure `x`. It is the only way to start one.
- `try f()` passes the error up. `f() catch e { … }` handles it. `let r = catch f()` stores a `result`.
- `e else { … }` on an `option` is `match e { some(x) => x, none => … }`, whatever `e` is, and all that holds for that `match` holds for it: a variable is lent or copied, `move x else { … }` takes what `x` holds, and the block holds nothing.
- `f() else { … }` is also for a caller that does not need the error. Where `f` can fail, it is what `f` gives, or else the block: `let port = parse(text) else { return }`. Where `f` cannot fail and gives an `option`, it is what the option holds, or else the block, also after `try`: `try find(key) else { 0 }`. So `else` takes a failure first, and an `option` only where none can happen. The block gives a value of the same type, or leaves. `else` binds as loosely as `catch`, and `try` and `catch` go only in front of a call.
- In a clause, such as `requires`, `ensures` or `example`, a `catch` or an `else` stands only in brackets, since `extern fn … requires x else 0` has an `else` of its own.
- An empty `catch e { }` is an error, because nothing uses `e` and the failure is lost. `catch _ { }` ignores it on purpose. No other name does, `_e` included.
- `try` and `await` bind to one call: `try f() + try g()` marks both exits.
- Every propagating `try` records its location in a sixteen-entry ring, so a report shows where an error began.

### Cancellation

- Every `await` may end the task. That is part of the meaning of `suspend`, so the signature already says it.
- It is not a failure and cannot be caught. `defer` and `errdefer` run, and the task ends.
- It is noticed when an operation of the runtime starts or waits. One operation either happens or is cancelled, never both. If it happened, its result is delivered, and the task ends at its next one. A cancelled read returns only when the kernel has released the buffer.
- What a helper thread does for a file cannot be cut short once it has begun, as a call of C that waits cannot. The work of an isolate can. The task goes on when it returns, and only then does its cleanup run. A pipe or a terminal to which nobody writes may keep an `open` or a `read` for ever, and no `within` ends that.
- `read_all` and `write` are several operations, so a cancelled one may have done a part. The file is then fit only to be closed or discarded. A connection says by itself what it is still fit for, see Connections.
- `defer`, `errdefer` and `drain` may await and are shielded from cancellation. So are `close`, `discard` and `persist`, because they consume a linear value. A nursery inside is shielded too, and can still be cancelled by its own `within` or by a task that fails.
- A cancelled scope has five seconds for what is shielded, counted from the first moment after the cancel when it waits there. Overrunning them traps.

### Cleanup

- `defer stmt` runs on every exit from the scope. `errdefer stmt` runs on failure and cancellation.
- A value named in a `defer` stays usable but cannot be moved. One named in an `errdefer` may be moved, which disarms it, and must be consumed before a normal exit. What an `errdefer` takes must be there where it is written: a value that was moved before is refused, even if the name gets a new one later.
- A function that takes a value by `move` consumes it on every path, including failure. After `fs.persist(move tmp, path)` fails, no temporary file is left.
- A value's state must agree wherever paths join, and may not change across a loop iteration, to which the condition of a `while` belongs. There are no hidden runtime flags.
- **An arm drops what only another arm moved.** After `if keep { push(mut all, move name) }`, `name` is gone on both paths, and the path without the move drops it. This holds for the arms of an `if`, a `match` and a `with … else`, and an `else` that is not written counts as an arm. The compiler knows each such place, so nothing is asked at run time.
- It drops at the end of that arm: after the arm's value is made, its `defer`s have run and what a `with` opened is closed, and before the next statement. Several values go in the reverse of the order in which they were made. An arm that leaves by `return`, `break`, `continue` or `fail` meets nobody. It keeps what it has until it leaves, as before.
- So a value may end sooner than its block. For a `channel.sender` this counts: if one arm gives it to a task, the other ends it there, and the receiver may be `over` before the function returns. Who still wants to send moves a `copy`. An `errdefer` that takes the value is disarmed on both paths.
- Refused as `E0207` is a linear value, which is never dropped by itself, and one of type `t: any`, which may be linear; so is a value to which a task or the value of the arm still refers. The right side of `and` and `or`, and the block of a `catch`, are no such arms: there a move needs an `if` around it. Using the value afterwards is `E0214`, which names the move and the drop.
- Where the value of an `if` or a `match` leaves the function, by `return` or as its final value, the arms do not join. Each leaves by itself, as if it had a `return` of its own, and drops what it did not move: `if found { name } else { "none" }` may give away `name`. The same holds for arms inside such an arm, for the blocks of a `with` and of a `catch` that end in such a value, and in a closure.
- So each arm has to use up what is linear by itself, and a `defer` cannot use what one of the arms gives away.
- The arms do join where the function goes on: in the value of a `let` or an argument, at the end of a nursery's block, which then waits for its tasks, and at a `yield`. They join as well where a function gives no value, so a last `if` that only does something is a step like any other.
- Deferred statements may not fail.

```lang
fn save(path: str, data: slice[u8]) fails fs_err needs { suspend, io.fs, alloc } {
    var tmp = try await fs.create_temp(path)
    errdefer await fs.discard(move tmp)
    try await fs.write(mut tmp, data)
    try await fs.persist(move tmp, path)
}
```

### Traps

A trap records the check, its operand values, the location and every task's state. Defers do not run. Nothing inside the isolate observes it: `isolate.run` fails with `trapped` in the function that called it, see Isolates.

## Concurrency

Concurrency is stackless tasks inside nurseries. Every pause is written `await`, and each task is a state machine whose size is known at compile time.

```lang
fn fetch(c: mut net.conn, path: str) -> string fails net_err needs { suspend, alloc } {
    try await send_line(mut c, path)
    try await read_all(mut c, 1 << 20)
}

fn fetch_both(a: mut net.conn, b: mut net.conn, left: mut string, right: mut string)
    fails net_err | timed_out
    needs { suspend, io.clock, alloc }
{
    try await nursery n within ms(500) {
        spawn(n, fn[mut a, mut left] { left = try await fetch(mut a, "/left") })
        spawn(n, fn[mut b, mut right] { right = try await fetch(mut b, "/right") })
    }
}
```

### Tasks and frames

- A callee's frame is embedded in its caller's, so `await f()` of a named function never takes it from the heap. A recursive one, or one through `fnptr` or `dyn`, has no fixed size and is written `await box f()`, which needs `alloc`. A chain of those has the same limit on its depth as other recursion.
- The body of a `for` over an `iter fn`, or of a `with` on an `access fn`, may not wait if that function recurses without `await box`, because the frames under the body have no fixed size. This is `E0703`.
- Several tasks may run one closure at once, each in a frame of its own. "Frames of given functions" says where those lie.
- A frame is its own live locals plus the largest callee frame, not the sum: callees that never overlap share space.
- Frames never move. A heap nursery grows by adding segments, and uses the memory of finished tasks again.
- `facts` lists each function's states and frame size, and warns above 4 KB.

### Frames of given functions

Whoever makes a function value, by writing a closure or by naming a function right in a call, lends it room for the frame of one call. Handing it down and calling it any number of times, one after the other, never touches the heap. A frame comes from the heap when there is no such room, or while it is in use, and a signature then says `alloc`. The room is for the thread that made the value, so an item of an `await par for` that another thread runs takes its frame from the heap.

- **No room.** An `fnptr` in a variable, or a name that is not itself the argument, such as `if b { f } else { g }`, has no room. Neither has one in a call with `box`. To pass it on as a `fn` that may pause, the type it goes to says `alloc`. Where that type is that of a parameter that the clause names, and so open, whoever passes it needs `alloc`.
- **In use by a task.** A call that needs `alloc` for itself may start tasks. So a `fn` that may pause says `alloc` in its type if a closure takes it along into such a call or into a `spawn`, if the items of an `await par for` call it, or if it goes into one such call twice.
- **In use further out.** `f(g)` needs `alloc` where both may pause and `g` may lead back to `f`: when `g` is itself a parameter or takes along a function that may pause. A function that `g` takes along says `alloc` in its type.
- A `fn` with an open type does what its caller lets it do, so `needs { await f }` covers its frame. A `mut fn` or `move fn` runs once at a time, so only the first of these rules concerns it.
- A `dyn[shape]` stands for a type parameter bound by `shape` only if every method there with `suspend` also says `alloc`.

```lang
fn each(n: i64, f: fn(i64)) needs { await f } { for i in 0..n { await f(i) } }

fn at_once(f: fn(i64) needs { suspend, alloc }) needs { suspend, alloc } {
    await nursery n {
        spawn(n, fn() { await each(3, f) })
        await f(9)
    }
}
```

This is about frames. The runtime keeps its timers, and the operations of the system that are under way, in lists of its own that may grow without an `alloc` in any signature.

### Nurseries

- The tasks of a nursery take turns on the thread that opened it, so `spawn` does not need `par`. Only `par for` uses other cores.
- `nursery n` grows on the heap, so its `spawn` needs `alloc`. `nursery[4] n` has four slots and needs no heap; `await spawn(…)` waits for a free one.
- The slots of `nursery[k] n` lie in the frame of the function that opens it, each as large as the largest of its tasks' frames, and `facts` shows what that makes the frame. So `k` is a number that is written there, from 1 to 1024 (`E0106`). Every frame has a known size: one that leads back to the function needs `box` (`E0703`), and then that frame comes from the heap, which needs `alloc` as ever.
- `spawn` without `await` is refused there (`E0701`), since it may wait. A task gives its place back when it ends, however it ends: done, failed or cancelled, and after its cleanup. The place goes to the `spawn` that waits for it.
- No task can name its own nursery, so the one that waits is the block of the nursery, or of a nursery written within that block. If the tasks wait for something that it does only after its `spawn`, that is a deadlock, and the trap lists it as waiting in `spawn` for a place.
- A task may capture by reference only variables declared outside the nursery block. Anything else is moved in.
- A captured variable stays held until the nursery ends, for the parent and its `defer`s too. A captured view must have been bound outside the nursery block.
- `spawn` takes a closure written on the spot, not a function's name or a closure held in a variable. It may name an outer nursery, but not from a `defer`.
- A task spawned inside a loop may not capture by `mut`. Its read captures are held for the whole loop, including the condition and the statements before the `spawn`.
- A nursery's name is not a value. It cannot be passed, stored or captured by a closure.
- A nursery's value may not be linear, and a linear value may not be returned from inside one.
- Every spawned task starts, even under cancellation, so moved-in linear values reach their cleanup. A cancelled `await spawn` still waits for its slot and starts the task, and then the one that called it ends. So what a task takes along is always dropped or used up by that task. A cancel of the caller alone, such as by a `within` of a nursery around it, does not shorten the wait for a place.
- Leaving the block waits for the tasks, also by `return` or `break`. The block's own `defer`s run before that wait.
- When a task ends in a failure, its siblings are cancelled and waited for, and the nursery fails with the first error. The block counts as a task here. A failure also wins over a `return` or `break` with which the block ended.
- The block's `defer`s and `errdefer`s run when the block ends, before the wait for the tasks. A task that fails after that sets off no `errdefer` of the block.
- Nothing else stops a nursery from inside. A task that should end the others fails with a declared error, and the caller catches it.
- `within d` cancels the nursery, including code in its own block, after `d`, and needs `io.clock`. `ms` and `sec` make a duration and need no import. The nursery fails with `timed_out` if the timer fires before the last task has ended and before any has failed. One slow call needs no extra task: put it directly in the block.
- **A socket is not raced against a channel.** Two tasks, of which the first to end fails and so cancels the other, wait for whichever comes first. A `read` of a socket loses that every time the channel has something, also with bytes already there: a cancelled read has taken nothing, and it never gets as far as to take them. The shape that hears both is a task that only reads and is never cancelled between two reads, and sends each part into a channel of one. Both sides of the wait are then channels, and the channel of one holds back a client that sends faster than it is read:

  ```wave
  spawn(n, fn[mut incoming, move parts] {
      while true {
          let part = await net.read(mut incoming, 4096) catch _ { break }
          let ended = len(part) == 0
          await send(parts, move part) catch _ { break }
          if ended { break }
      }
  })
  ```

### Turns

The tasks of a thread share one queue, and each runs until it must wait or ends.

- `spawn` puts the new task at the end of the queue, and the parent goes on. A task whose wait is over goes to the end too.
- An awaited operation that need not wait goes on at once, and counts as a turn, as does going on after a wait. `put`, `offer`, `poll`, `notify` and `spawn` in a nursery that grows are not turns; `await spawn` is one, taken before the new task joins the queue. At the 64th turn the runtime looks at io and timers, and then a task that is still running goes to the end.
- Timers fire by due time, and by age when that is the same. All that are due fire before any task goes on. A task that ends at the moment its nursery's `within` fires is too late.
- Items and room in a channel go to whoever has waited longest. An item put after the receiver is gone is dropped.
- A signal remembers one `notify`, and each `notify` ends one `wait`.
- A cancel calls back the nursery's block first, then its tasks in the order of their `spawn`, each before the tasks of its own nurseries.
- Opening a nursery does not notice a cancel; its end does. How a nursery ended is settled when its last task ends, and its own failure counts for more than a cancel from outside.
- A `sleep` of zero or less does not wait. A `within` of zero or less fires at the next look at the timers. `ms` and `sec` trap when the time does not fit in an `i64` of nanoseconds, and `channel.new` traps when it is asked for room for less than one item.
- The locals of a block end after its `defer`s, the last one made first. That decides when the last sender is gone.
- Each end of a channel that goes, and each slot, counts before the next one does, also when a cancelled block lets go of several at once. So room that comes free just before the receiver goes is given to whoever waits for it, and only the next one that waits gets `channel.closed`. What still lies in a channel goes with its receiver, the oldest item first.
- Cleanup that takes exactly five seconds is in time.
- When a task traps, no `defer` of any task runs.
- In a `test` the clock is virtual, and moves only when no task is ready. A seed may let another ready task go first. Without one the order is always the same. `wave check --seed N` and `wave run --seed N` set it; 0 keeps the order, and `run` then uses the virtual clock too.
- Outside a test the system decides which io ends first. An operation of `net`, in a test too, and in a compiled program also one of `fs` that takes a path or writes behind a file, a `read` of more than was read ahead, of `term` too, and a call of C that waits, always waits for its turn. The interpreter does files and standard input at once, and other tasks wait meanwhile.

### Data parallelism

```lang
fn scale(v: mut slice[f32], k: f32) needs { par } {
    par for mut part in chunks(mut v, 4096) {
        for mut x in part { x *= k }
    }
}
```

The body may read anything outside it and mutate only its own item. The item sequence must come from a runtime iterator that lends disjoint pieces. While it waits, the caller runs only items of its own loop, and finishes them itself if no worker is free, so a `par for` under a lock cannot deadlock.

- **What it goes over.** A range, `vec`, `slice`, `array`, `buf`, `map`, or `chunks`. What gives one item after the other, such as `words` or an `iter fn`, is collected first.
- **Which item it is.** `par for i, mut part in chunks(mut out, 64)` names the place of each piece, which begins at `64 * i` of the list.
- **What the body may need.** `alloc`, `par`, `lock`, `io.term` and `io.clock`, and the methods and functions whose types say that they need no more. Not `suspend`, `ffi` or an effect that a caller brings in, unless its type has a limit that fits. C that a package answers for may be called if the package says `threads`, see C in a package. It takes nothing along, so it cannot move a value from outside either.
- **What it shares.** `atomic`, `signal.notify`, `offer`, `poll`, and copies of a `channel.sender` or a `blob`. A `print` writes its line whole, and which line comes first is open.
- **Order.** Items begin in order, in runs of neighbours. A thread takes the next run when it has done its last one, and a run gets longer while its items are short. So item 9 may begin before item 2 has, on another thread. Nothing in a plain body can wait for another item.
- **Failures.** When several items fail, the function fails with the error of the first of them in the list. All items before that one have run, so it is the same error every time. Some after it may have run too.
- **Traps.** The first trap in time ends the program, and nothing of a second one is printed. Which it is, when several items trap or when one fails and one traps, may change from run to run.
- **Order of results.** Nothing is added up behind the program's back. A sum of fractions over parts is written as a loop over the parts, and gives the same bits on any number of cores.
- **The first that fits** is the first that fails: `par for i, x in v { if fits(x) { fail at(i) } }`. No item behind it begins once it is found, and it is the same one every time.
- **Threads.** A `par for` starts one helper for each other core, at most 64 in all, and no more than it has items to give away. What counts are the cores that the program may run on when its first loop begins: on Linux those that `taskset` or a container leaves it, elsewhere those that are online. A limit on processor time, as a cgroup sets it, is not looked at yet. A helper without work sleeps. The loop allocates nothing: helpers and their stacks belong to the runtime, as those for files do. If the system gives no thread, the caller does the items.
- **Stack.** An item counts its calls from where its loop stands, so "the stack is full" comes at the same depth on every thread.
- **In a test** and under `run --seed`, items take turns on one thread. A seed may go on with another item at each atomic and at the end of each item; without one they run in order. The other tasks of the thread stand still until the loop ends, compiled as well. What the seed says of items changes nothing about which task goes next.

A `par for` whose body waits is written `await par for`, and needs `suspend` and `alloc` as well as `par`: like a nursery that grows, it has frames for the items under way.

```lang
fn hits(paths: slice[string], word: str, out: channel.sender[string])
    fails fs_err | channel.closed
    needs { suspend, par, io.fs.read, alloc }
{
    await par for path in paths {
        let text = try await load(path)
        if contains(text, word) {
            try await send(out, copy path)
        }
    }
}
```

The first of these has a bounded number of items under way, on every core. The second has all of them at once, on the thread of its caller:

```lang
fn bounded(urls: slice[string]) needs { suspend, par, io.net.connect, alloc } {
    await par for url in urls { await fetch(url) }
}

fn at_once(urls: slice[string]) needs { suspend, io.net.connect, alloc } {
    await nursery n {
        for i in 0..len(urls) { spawn(n, fn[move i] { await fetch(urls[i]) }) }
    }
}
```

- Each item stays on the thread that began it, and that thread finishes it before it begins another. The caller's task helps with items here too, while other tasks of its thread go on.
- Items begin in order. At least four of them are under way at once, or all if there are fewer, however few cores there are. How many more depends on the machine, and a program must not count on it: an item that waits for one that has not begun may wait for ever. A test runs four at a time, so it shows a program that counts on more.
- So the loop bounds how many items wait at once: compiled programs have 16 under way on each thread now, and on all threads together at most half as many as the files that the program may have open. So each item can hold one. Whoever wants all of them at once, such as a thousand downloads, takes a nursery with a task for each, which waits just as well on one thread.
- An item that never ends keeps its place. A loop with an item for each connection that serves it for as long as it is open serves only as many as are under way, and the rest get no answer. Let one task accept and give the connections through a channel to one item for each core, which spawns a task for each, as `examples/cores.wave` does.
- A short loop does not pay. Waking the other threads takes about 25 µs in all on an Apple M2 Pro with 10 cores, and the first such loop of a program 0.4 ms more, in which they start. A loop of one item runs on its caller's thread.
- The body may need `suspend` and io besides what that of a plain loop may, but not `ffi`. For C that a package answers for, the same holds as in a plain one.
- `break` and `return` out of the body of either form are errors, `E0713`. `continue` ends the item.
- The first failure in time ends the loop, as in a nursery: no further item begins, items that wait are cancelled, and once those under way have ended the function fails with it. In a plain `par for` nothing is cancelled, so there it is the first in the list. Cancelling the caller of an `await par for` cancels its items in the same way.
- Tasks never change threads. Each thread that takes part has its own queue, timers and io, for which it holds two open files on Linux and one on macOS until the program ends. There are never more threads than an eighth of the files that the program may have open, so that most are left for the program. Only channels, signals and the end of the loop reach from one to another.
- Items leave a channel in the order of their `put`. Takers on several threads may go on in another order than they took in.
- What was put for a waiting task has arrived, also when the task is cancelled before it goes on. It then drops the item itself, and its next wait sees the cancel.
- A deadlock is reported when every thread that takes part is idle, no timer, io or call into C is left, and no `hook` is open that could send something, and it lists the tasks of all of them. A cleanup of more than five seconds lists those of its own thread.
- To wake a thread that sleeps takes 2 to 3 µs on an Apple M2 Pro, measured on a busy machine. In Go it is 0.14 µs between goroutines, which then run on one thread, and 17 µs when each is bound to its own. So a channel between threads pays when an item is worth clearly more than that, or when the other side is awake, and not for small messages back and forth.

### Shared types

Only these can change through a read reference.

| Type | Use | Needs |
|---|---|---|
| `channel.sender[t]`, `channel.receiver[t]` | Bounded channel; each end is a value that can be moved to a task or isolate | `suspend`; `offer` and `poll` need only `par` |
| `mutex[t]` | `with mut g = lock(m) { }` | `lock` |
| `atomic[t]` | Counters, flags and small state machines | `par` |
| `signal` | `notify` it, `await wait` for it | `suspend` to wait; `notify` needs nothing |
| `hook[s]` | `with mut g = hook.state(h) { } else { }`, and the handlers that C calls | Nothing |

- `let channel(tx, rx) = channel.new[job](16)` makes a channel with a fixed capacity. `copy tx` adds a sender. Receivers and signals cannot be copied.
- `recv` returns an `option`, which is none once every sender is gone. An unused `tx` that the parent keeps is a sender too. Items arrive in the order of their `put`. `recv` only reads the receiver, so several tasks may take from one channel, and each item goes to one of them.
- `for await x in rx { … }` takes one item after the other, and ends when `recv` would give none. It is a `while true` with a `match await recv(rx)`, so it needs `suspend` and may be cancelled at each wait. The body owns `x`, and uses up one that is linear in every round. The receiver is only read, so what is left after a `break` is still in it, but nothing can move it inside the loop. A linear receiver needs its `defer await drain(move rx, …)` before the loop, because a cancel leaves from there. A plain `for x in rx` is refused, since it would not say that it waits.
- `poll(rx)` never waits, and does not notice a cancel. It gives `item(x)`, `empty` when nothing is there yet, or `over` when `recv` would give none. The two look different because a loop that takes the first for the second loses what comes later. A loop that only polls never waits, so it keeps its thread, and no other task of it goes on. So wait with `recv`, and `poll` for what else is there:

  ```
  match await recv(rx) {
      some(first) => {
          push(mut batch, first)
          while true { match poll(rx) { item(x) => push(mut batch, x), empty | over => { break } } }
      },
      none => { return },
  }
  ```

- A receiver of linear items is itself linear. `drain` closes the channel, waits for slots already reserved, and consumes what is left.
- `try await send(tx, move j)` waits for room and puts the item there. When no receiver is left it fails with `channel.closed`, and the item is dropped, as it is when the task is cancelled before there is room. So `send` takes nothing linear.
- `with slot = try await reserve(tx) { put(move slot, move j) }` does the same in two steps, for what is linear or is only made once there is room. An unused slot is released when the block ends, and the block may wait. `reserve` fails with `channel.closed` once no receiver is left. The wait can be cancelled; the `put` cannot, so an item is never lost between the two.
### Mutexes

A `mutex[t]` holds one value that several threads and tasks share. `mutex.new(x)` moves the value in, and only a block gets to it. Tasks and the items of a `par for` share a mutex by reading the variable that it is in.

```lang
type ledger = struct { total: i64, lines: vec[string] }

// accepted
fn book(m: mutex[ledger], amount: i64) needs { lock, alloc } {
    with mut l = lock(m) {
        l.total += amount
        push(mut l.lines, "{amount}")
    }
}

// refused, E0502: taking a mutex is an effect
fn peek(m: mutex[ledger]) -> i64 {
    with l = lock(m) { l.total }
}
```

- **The block ends the hold**, however it is left: at its end, by `return`, `break`, `continue` or a failure. Its `defer`s run first. There is no other way to take a mutex or to give it back.
- **No reference leaves the block** (`E0307`), since what it refers to is shared again. A copy leaves.

  ```lang
  // accepted
  fn name(m: mutex[string]) -> string needs { lock, alloc } {
      with n = lock(m) { copy n }
  }

  // refused, E0307
  fn size(m: mutex[string]) -> i64 needs { lock } {
      let n: str = with s = lock(m) { s }
      len(n)
  }
  ```

- **A block waits for nothing** (`E0716`). It has no `await`, no `yield`, no `io.term`, no call that needs `lock`, and no call of a function value or interface method whose effects are not spelled out, because it might do any of these.

  ```lang
  // accepted: it is printed afterwards
  fn add(m: mutex[i64], x: i64) needs { lock, io.term, alloc } {
      var now = 0
      with mut n = lock(m) {
          n += x
          now = n
      }
      term.print("{now}")
  }

  // refused, E0716
  fn add_and_tell(m: mutex[i64], x: i64) needs { lock, io.term, alloc } {
      with mut n = lock(m) {
          n += x
          term.print("{n}")
      }
  }
  ```

- **Several at once.** `lock(a, b, …)` takes them in the order of their addresses, so two threads that ask for the same two the other way round cannot wait for each other. The same mutex may be there twice, which valid data can produce, so the `else` is required, and runs in that case with nothing held (`E0114`). With one mutex there is no `else`.

  ```lang
  // accepted
  fn pay(from: mutex[i64], to: mutex[i64], amount: i64) -> bool needs { lock } {
      with mut a, mut b = lock(from, to) {
          a -= amount
          b += amount
          true
      } else { false }
  }

  // refused, E0114
  fn pay_blind(from: mutex[i64], to: mutex[i64], amount: i64) needs { lock } {
      with mut a, mut b = lock(from, to) {
          a -= amount
          b += amount
      }
  }
  ```

- **What it holds is a value of its own** (`E0717`): no reference, nothing linear, no `dyn`, no `signal` and no `channel.receiver`. A type parameter says so with the bound `mutex.value`. A mutex cannot be copied, compared or shown.

  ```lang
  // accepted
  fn guard[t: mutex.value](x: move t) -> mutex[t] { mutex.new(move x) }

  // refused, E0717
  fn guard_signal() -> mutex[signal] { mutex.new(signal.new()) }
  ```

- **A mutex never goes into an isolate and never comes out** (`E0714`). Work in one takes no mutex at all (`E0715`). What several sessions share stays with the caller, and the work asks for it through `isolate.outside`.

  ```lang
  // accepted
  fn session(ask: fn(i64) -> i64 needs { suspend }) -> i64 needs { suspend } { await ask(1) }

  fn served(m: mutex[i64]) -> i64 needs { suspend, lock, io.clock, alloc } {
      await isolate.run(mb(1), ms(100), session, isolate.outside(fn(x: i64) {
          with mut n = lock(m) {
              n += x
              n
          }
      })) catch _ { 0 }
  }

  // refused, E0714
  fn read(m: mutex[i64]) -> i64 { 0 }

  fn lend(m: mutex[i64]) -> i64 needs { io.clock, alloc } {
      isolate.run(mb(1), ms(100), read, m) catch _ { 0 }
  }
  ```

- **A handler of a `hook` takes no mutex** (`E0806`). C may call it from inside a `lock` block, on the thread that holds the very mutex that it would wait for.

  ```lang
  // accepted: what happened goes to the program's loop, which takes the mutex
  extern fn on_key(out: channel.sender[i32], key: i32) needs { par } else {} {
      _ = offer(out, key)
  }

  // refused, E0806
  extern fn count_key(total: mutex[i64], key: i32) needs { lock } else {} {
      with mut n = lock(total) { n += 1 }
  }
  ```

- **No poisoning.** A trap runs nothing, so it gives no mutex back, and whoever waits for one that it left held ends with the isolate or the program that trapped. So nobody sees a value that a trap left half changed. An export that says `fails` and needs `lock` does not contain a trap: it ends the process, see Calling Wave from C.
- **Tests and seeds.** Interpreted, and under `--seed`, no other item of a `par for` takes a turn while a mutex is held. Tasks cannot, since the block waits for nothing.
- **What it costs.** A mutex that nobody holds is taken and given back with one atomic step each. Who finds it held sleeps in the system, on a futex on Linux and with `os_unfair_lock` on macOS, and nobody turns in circles. `experiments/mutex` sets it beside `pthread_mutex_t` of C and `sync.Mutex` of Go, around one addition. In the middle of 15 runs on a busy x86-64 machine under Linux, one that was free took 21 ns here, 29 in C and 22 in Go, and with four threads 21, 25 and 31. The runs lay further apart than the three, from 9 to 45 ns here, so this says they are of one kind and not which is faster. It is to be measured again on a quiet machine, and not at all yet on macOS.
- **What C does is C's.** A child of `fork` in which C goes on has each mutex as it was, held for ever if another thread held it.

**What is proved.** `proofs/Lock.lean` is a model of threads that take the mutexes of a block one at a time from the lowest address on, and may trap anywhere. In every interleaving: two never hold one mutex (`exclusive`); who uses a value holds its mutex, and no reference is there outside of the block that it came from (`used_by_holder`); a mutex that can be taken holds a value that no trap left half changed (`whole`); who waits for one that a trap left held is of the isolate that trapped (`waits_for_its_own`); the body of a block can always go on (`holder_runs`); and while no thread has trapped, there is always one that can, so mutexes cannot deadlock (`no_deadlock`). Without the one order it can (`unordered_stuck`).

**What is not.** That the checker refuses what the model rules out is tested, by `tests/reject`. Which references a program can put where is the hold rule, whose proof in `Joined.lean` does not have locks in it: the two models are not joined. The model has no channels, no calls of C, no body that runs for ever and nothing under the atomic word. The code in `src/mutex.h` is tested by `tests/par.py`, under the thread sanitizer and with mistakes put in, and on Linux only: the path for macOS has not run.

### Atomics

`atomic[t]` holds a `bool`, an integer or an id. It offers `load`, `store`, `swap`, `add`, `max`, `bit_or`, `bit_and` and `cas(a, expected, new)`, which returns the value it found. The others that change it return what was there before, except `store`. `add` and `max` are for numbers, and `bit_or` and `bit_and` for numbers and `bool`. `add` traps when the sum does not fit, as `+` does; another thread may see the wrapped number in the moment before the program stops.

- **One memory order.** Every atomic operation is sequentially consistent. There is no `relaxed` or `acquire` to choose. Ordinary data cannot race, so every real run matches some interleaving of whole steps, and the simulated runtime can switch between the items of a `par for` at each atomic to search for bad ones. Weaker orders would break that, so only the runtime uses them. The price is an uncontended add at 3.8 ns where a relaxed one takes 2.0 ns; loads and stores measured the same.
- **Only what the chip can do.** An atomic the target cannot perform without a hidden lock is a compile error. Small microcontrollers have no `cas`.
- **Padding is explicit.** `atomic.padded[atomic[u64]]` keeps two counters off one cache line. It is a struct with one field: `atomic.padded(value: atomic.new(0))`, and `add(hits.value, 1)`. `facts` warns about a list of unpadded atomics that the body of a `par for` uses.
- **No spinning.** Wait with a `signal` or a channel. A `while` that only re-reads an atomic is an error, since it can hang its thread. So is one that repeats a `store`, `swap`, `max`, `bit_or`, `bit_and` or `cas` with the same values, which is a lock made by hand. A `cas` that tries again with what it has just read is fine, and so is a loop that counts its rounds.

| Apple M2 Pro | Cost of one add |
|---|---|
| One thread | 3.8 ns |
| 4 threads, own counters 128 bytes apart | 4.1 ns |
| 4 threads, own counters side by side | 109.9 ns |
| 4 threads, one shared counter | 110.0 ns |
| 4 threads, one mutex | 76.0 ns |

Lock-free containers cannot be written in the language. They need two threads to share a slot that is not atomic, and a way to know when a removed item may be freed, which no rule here can check. The library supplies them as trusted runtime code: channels, a one-writer one-reader ring that interrupts can fill, and a work queue. A program can still build lock-free counters, flags, bitmaps and id allocators from atomics.

### Isolates

An isolate is what a trap destroys. It has a heap of its own, reads what the caller lends it, and gives back a copy of its result.

```lang
fn page(r: request) -> vec[u8] needs { alloc } { written(answer(r)) }

fn served(r: request) -> vec[u8] needs { io.clock, alloc } {
    isolate.run(mb(16), ms(500), page, r) catch _ { copy bytes("HTTP/1.1 500 Internal Server Error\r\n\r\n") }
}
```

`isolate.run(memory, time, f, …)` calls `f(…)`, evaluates the arguments inside, and gives what `f` gives. It fails as `f` does, or with `isolate.ended`, which is `trapped`, `too_much`, `too_late` or `no_place`. The last comes only where it is awaited. So `check` insists on a `try` or a `catch`, and neither limit can be left out. For work that waits, `time` is the longest that it may go on without waiting, and `within` limits the whole. The trap is printed as always, and `catch _` hides no bug.

- **In.** The work only reads what is outside. The caller stands still meanwhile, so a trap leaves everything there whole. A `mut` or `move` of something outside is refused with `E0714`: a trap would leave it half changed, or lose it. Work that waits may take what is open along by `move`, see below.
- **Out.** What the work gives, and what it fails with, is a value that can be copied, and is copied into the memory of the caller. A `string`, or a list of plain values, that takes more than 1 KB is handed over instead, with the room it has. Nothing is copied on the way in.
- **Never across,** in either direction: channels, atomics, signals and hooks, which others can change; a `blob`, whose count a trap would make wrong; a `dyn`, a closure, a `cptr` or a value of an unknown type parameter, which may hold one of these. This is `E0714` too, and names the field that holds it.
- **For any type.** A function that takes a type parameter into an isolate, or gives out what the work of one gives, says so with the bound `isolate.value`: `fn served[s: isolate.value](settings: s, …)`. It stands for exactly what crosses, `fnptr` included, and `number`, `int` and `atomic.value` contain it. So whoever calls such a function with a type that does not cross hears it there, as `E0113` with the field, and the inside of the function can change without breaking anybody.
- **No type promises it in its declaration.** It follows from what the type holds. A public type that does not cross has the line `stays out of isolates` in `spec.lock`, so a private field that takes this from its users is `weakened`, and `wave update` and `wave publish` tell it.
- **The work** is the name of a function, or a `fnptr`. It may need `alloc`, `io.term` and `io.clock`, and anything else is refused with `E0715`, also C that a package answers for. What it has printed stays printed. An isolate may hold others, and `par for` may start one for each item.
- **Memory.** The limit is in bytes, `mb(n)` is n MiB, and a limit below 1 traps. It counts the 64 KB pieces that the heap takes and each block above 1 KB, not each `alloc`. So it is rounded up to 64 KB, and one that is much smaller than the work's lists have kinds of sizes ends early. What an inner isolate takes counts for the outer ones as well, and the one whose limit is reached ends. If the system has no more memory, the innermost ends with `too_much`. Linux may end the process instead, which nobody can catch. The interpreter counts its own values, which are larger, and allows as much more. So work that has room compiled has room there too, and what ends compiled may go on there.
- **Time.** The limit is a `clock.duration`, and so `isolate.run` needs `io.clock`. It holds for the work and not for the copy of the result. The deadline of an outer isolate holds inside of it as well, and whichever comes first counts. Where work of an isolate may run, each round of a loop looks whether it is over, or each block of up to 1,024 rounds, and so does each function that may recurse. Work that ends before anybody looks is not late, also with a limit of zero or less, and none is ended before its time.
- **How late.** Work that goes on in loops and calls ends as soon as the system wakes the helper: 1 to 3 ms after the deadline on a Mac with little to do, and some 10 ms on a busy one. Nothing cuts an operation of the library short, and its time grows with what it works on: a `sort` of 5 million integers takes 60 ms, `term.read_line` waits for as long as nobody types, and `term.print` for as long as nobody reads. The same holds for dropping a value: a million lists take 130 ms on Linux, and a deadline that comes meanwhile is not seen before the last of them is gone. Behind `sort`, `read_line` and `print` the work looks at once. Behind any other, such as copying a list of 100 MB, it may take 0.13 s more, since all threads pay for being asked to look: the helper asks for 2 ms at a time, and rests in between for 4 ms and then twice as long each time, up to 128. So work that does nothing but copy such lists, one after another, may go on for some seconds. While one thread is stuck, work on others takes up to 4% longer.
- **In a test** time stands still while nobody sleeps, so for this limit `check` counts each step of the interpreter as 50 ns. `check` gives up after 50 million steps, as everywhere, so a test of work without an end needs a limit below 2.5 seconds. Under `wave run` the limit is real time, and the interpreter is slower than a compiled program.
- **The helper.** One thread sleeps until the first deadline of all isolates. The first isolate starts it, and it ends a second after the last one. After a limit of up to 10 ms it looks 64 times more, each time after as long as that limit, since to wake it for the next one costs more. It does so also while one with a long limit is open. With long limits alone it sleeps until the first of them. If the system has no thread left for it, `isolate.run` traps.
- **Stack.** The work goes on with the stack of the caller, and its limit. Recursion without end is a trap like any other. A crash of the process is not one, and ends it.
- **Cost.** A program without isolates has the same machine code as before there were any. In others, measured on one busy Mac: about 27 ns around an empty function, of which 9 are for the time limit, some 65 ns around one that gives an answer of 400 bytes to 20 KB, and a tenth more where the work makes 200 lists. A trap takes 2.5 µs with its message, and needs no search for the way back. `examples/server.wave`, with each answer made in one, serves 258,500 requests a second on one thread of an i7-14700F instead of 263,200: 1.8% less, with answers of some hundred bytes (measured before the time limit, and before large answers were handed over). The looks at the deadline are only in functions that an isolate can reach, and all others have the same machine code as without isolates. Which those are follows from the calls. A pointer to a function counts as one to each function whose address is taken as that type. In there the looks cost nothing that could be measured in 12 of 16 kernels and in a function that only calls itself, and 2%, 2%, 4% and 13% of the cycles in the map, the heapsort, the prime sieve and the calculator, whose loops have a few instructions each.

**`await isolate.run(…)`** lets other tasks go on while the work takes long. It needs `suspend` and `par` as well, since another thread may do the work. Everything else is as without `await`, which stays on its own thread and changes nothing for others.

```lang
fn served(r: request) -> vec[u8] needs { suspend, par, io.clock, alloc } {
    await isolate.run(mb(16), ms(500), page, r) catch why {
        copy bytes(if why == no_place { "HTTP/1.1 503 Service Unavailable\r\n\r\n" } else { "HTTP/1.1 500 Internal Server Error\r\n\r\n" })
    }
}
```

- **It may begin twice.** The work begins on the thread of its task. If it is not done after 0.2 ms it is thrown away there, without a word, and begins again from the start on a helper thread, while the other tasks go on. No task and no running work ever moves. An isolate changes nothing outside, so nobody can tell, but for the clock: `clock.now` in the work may be asked a second time, and then says a later time. What the first start comes to within its 0.2 ms is the outcome, a failure or a trap as well.
- **What can be heard begins once.** Work that is about to print, to read from the terminal or to begin an isolate of its own, whose trap would be told, goes to the helper before it does.
- **Why 0.2 ms.** That is what one request can cost all others on its thread, and most work is done before a helper would have heard of it. `experiments/away/` measures it on `examples/server.wave`. The slowest hundredth of the short requests, in ms, on an i7-14700F with nothing else to do, with 5,000 of them a second, or 1,000 beside the endless ones:

  | Beside the short requests | No `await` | 5 ms | 1 ms | 0.2 ms |
  |---|---|---|---|---|
  | 50 a second that take 10 ms | 10.1 | 4.96 | 0.93 | **0.18** |
  | 500 a second that take 10 ms | 24,139 | 11,841 | 1.15 | **0.33** |
  | 12 connections with work that never ends | 10,233 | 4.82 | 0.71 | **0.20** |

  The thread that watches the deadlines takes 0.40% of a core with 0.2 ms, and nothing that shows with 1 ms. With short requests alone the server answers 247,000 a second with `await` and 249,000 without, as the middle of 14 runs in turns. So `await` itself costs a short request about 1%, and 0.7 to 2.0% in four ways to run the server, whatever the first start has. The number is the same in every program, and stands in `src/away.h` alone.
- **What is lent** stays lent until the `await` is over, as for any call.
- **Helpers.** There is one fewer than the program has cores, at least one and at most 64. They are neither those of `par for` nor those for files and C that waits, and each has a stack as large as the program's. The count of open calls goes on there, so recursion without an end is the same trap. If the system has no thread for the first of them, `await isolate.run` traps, and with some it makes do.
- **The limit** counts from the start on the helper, not from the first start or from the wait for a helper. If all helpers have work, more of it waits in line, for as long as its own limit says and no longer. Then it fails with `no_place`, and has never begun there. So a caller waits at most 0.2 ms, the time for a place and the time for the work, and a server can tell that it has too much to do from a mistake of its own. A limit of up to 0.2 ms never leaves its thread.
- **Cancelled** work ends as if it were late, without a word, and the task ends once it has. That takes as long as "How late" says. Work that comes to its end before it has looked is finished, and its result is delivered.
- **In a test,** under `wave run` and with a seed the work runs in place, on one thread, and never fails with `no_place`. It gives the others one turn, as any operation does that is done at once. So a test does the same each time, and a `within` around it is only seen once the work is over.

**Work that waits,** such as a session with a client, goes into an isolate as a whole. Its `f` says `suspend`, and the `await` stands in front of `isolate.run`.

```lang
fn contained(c: move net.conn) needs { suspend, io.clock, alloc } {
    await isolate.run(mb(32), ms(100), session, move c) catch _ { }
}
```

- **It stays** on the thread of its task, goes on there after each wait, and never begins twice. So it needs no `par`, and there is no wait for a place. Work in there that takes long and does not wait gets an `await isolate.run` of its own, whose memory counts for both.
- **The time** begins again after each wait, so a session may last for days and still not hold up the others. `await nursery n within …` around it or in it limits the whole.
- **It takes along** by `move` a `net.conn`, an `fs.file`, an `fs.appended` or a `proc.child`, and nothing else. It may need all of `io`, and `par`. What it takes along or opens belongs to it until it is closed or moved into an isolate further in.
- **A trap** runs no `defer`. What belongs to the isolate is closed, and its children are ended, then its memory goes and the caller goes on. What it has sent or written stays so.
- **Cancelled** from outside, it ends as any task does: its `defer`s run, with five seconds for them.
- **It has one task.** A `spawn` or a `par for` in there, also far down, is refused with `E0715`, since a trap ends the task that it comes from and no other. The error names the function. A call through a `fnptr` counts as one of every function that the program has a pointer of that type to. Not built yet: tasks inside.
- **Memory.** Its heap begins with 1 KB instead of 64, since many that wait hold little. What the runtime keeps for it, such as a timer, is not counted. An answer is counted as soon as the work has it, and one that is larger than what is left is refused before it is there.
- **Cost.** The example server before `http` answered 4% fewer requests a second with each session in one, on top of each answer, and a connection that has asked once and waits holds 8.8 KB instead of 6.9 (an i7-14700F, the middle of seven runs in turns). A program without such work has nothing of this in it.

**What stays with the caller** is what several sessions share, or what a trap in one must not end: connections to a database, a cache, the connection of the session itself. The work gets a function that runs there, marked by `isolate.outside`.

```lang
type row = struct { id: i64, name: string }

fn look_up(names: slice[string], id: i64) -> row fails missing needs { alloc } {
    if id < 0 or id >= len(names) { fail missing }
    row(id: id, name: copy names[id])
}

fn session(ask: fn(i64) -> row fails missing needs { suspend }) -> i64 needs { suspend } {
    let r = await ask(3) catch _ { return 0 }
    len(r.name)
}

fn served(names: slice[string]) -> i64 needs { suspend, io.clock, alloc } {
    await isolate.run(mb(1), ms(100), session, isolate.outside(fn(id: i64) { try look_up(names, id) })) catch _ { 0 }
}
```

- **For the work** it is a function like any other, with `needs { suspend }` in its type, or more. So a `test` can run the same `session` without an isolate. Where that lets it make something, the type says `alloc` too.
- **It runs on the side of the caller,** in the same task, while the work stands still. What it makes and opens is the caller's, what it needs stands in the caller's `needs`, and it may wait, start tasks and begin isolates of its own.
- **The question** is only lent, so a parameter by `mut` or `move` is refused with `E0714`. The function reads it where it lies, and keeps a `copy` or nothing. **The answer,** and what the function fails with, are copied into the isolate and count for it. The types of all three obey "Never across".
- **What it changes** is captured by `mut`, as in any closure, and the work says `mut fn`. The work cannot be lent the same thing, not even to read (`E0312`), and two sessions at once cannot both change it. What sessions share goes through a channel, an atomic or a task that owns it. A closure that takes something along by `move` runs once, and is refused.
- **If it traps,** that is a trap of the caller: the work is thrown away with all that it has, and then the isolate around the caller ends, or the program. A part that may trap gets an `isolate.run` of its own in there, as in `examples/orders.wave`.
- **Time.** That of the work stands still, and begins again if the function has waited. It begins again too after each turn that others get, which is after 64 questions at the latest. So work that asks without end goes on like work that reads without end: nobody waits for it, and whoever is around can cancel it. Whoever wants a limit for the question writes `await nursery n within …` in the function.
- **Cancelled** in the middle of a question, the function ends first, with its `defer`s, which may still read the question. Then the work ends with its own.
- **Only work that waits** can ask. Other work may be on another thread, and may begin twice. `isolate.outside` stands right among what the work takes, and nowhere else.
- **Generic work** may ask too, and what it asks may name its type parameters. They are found as for any call, from what is written in brackets and from the other arguments, and each `isolate.outside` is given its type with those put in.
- **Cost.** A question changes heaps twice and copies its answer once, and each session has room for the frame of the function. Work that never asks does nothing more. `experiments/outside` measures both, and no figures are recorded yet.

### Interrupts

Interrupts, `irq` and the `core` profile are behind 1.0, see Roadmap. Until then `interrupt` and `import board` are refused (`E0001`). This is how they are meant.

With no globals, a handler receives what it may touch. It may need only `par` and `ffi`: it can never allocate, wait or fail. It takes no `move` parameters, because it runs many times. The binding is a hold, so the atomic and the signal outlive the handler.

```lang
interrupt fn on_press(presses: atomic[u32], ready: signal) needs { par } {
    _ = add(presses, 1)
    notify(ready)
}

fn main(led: mut board.led) needs { suspend, par, ffi } {
    let presses = atomic.new(0)
    let ready = signal.new()
    with irq(board.button, on_press, presses, ready) {
        while true {
            await wait(ready)
            board.toggle(mut led)
        }
    }
}
```

### What is and is not guaranteed

- Data races and mutex deadlocks are ruled out by the rules. The core of that is proved, mutexes in a model of their own, see Mutexes; isolates are only argued. C that calls back through an export, with an object that has a mutex in it which the thread holds, is a mistake of the C that nothing catches.
- Race conditions are not ruled out. Two correct atomic steps can still interleave in an order the author did not expect.
- A trap ends everything in its isolate. A service that shares one map between all requests under a mutex is therefore one failure unit. To survive a bad request, answer it in an isolate that only reads the map, and change the map with what comes out, or let a session ask for what it needs of the map by `isolate.outside`. To survive a mistake in what reads the requests, put the whole session into one.
- Tasks can still wait on each other in a cycle through channels. When nothing on an executor can run, and no io, timer, running call into C or other thread can wake it, the executor traps. It lists every task, and for one that waits in `recv` the tasks that hold a sender.
- A task that computes without awaiting blocks its thread, in an isolate until its deadline, and in one that is awaited for 0.2 ms, unless its work waits.
- Runs under the simulated runtime replay exactly. The thread-per-task lowering passes a baton, so it takes the same turns.

## Contracts

A function's signature, contracts and examples form its spec. The body is everything else. The two are hashed separately, and an agent may change bodies freely but not specs silently.

```lang
type account = struct { pub id: u64, balance: i64, version: i64 }
    invariant balance >= 0

pub fn withdraw(a: mut account, amount: i64)
    requires amount > 0 and amount <= a.balance
    ensures a.balance == old(a.balance) - amount
    changes a.balance
{
    a.balance -= amount
}

fn clamp(x: i64, lo: i64, hi: i64) -> i64
    requires lo <= hi
    ensures lo <= result and result <= hi
    ensures result == x or result == lo or result == hi
    example clamp(5, 0, 3) == 3
    example clamp(-1, 0, 3) == 0
    traps clamp(1, 3, 0)
{
    if x < lo { lo } else if x > hi { hi } else { x }
}

fn insert_sorted(v: mut vec[i64], x: i64) needs { alloc }
    audit requires all i in 1..len(v): v[i - 1] <= v[i]
    audit ensures all i in 1..len(v): v[i - 1] <= v[i]
    audit ensures count(v, x) == count(old(v), x) + 1
    ensures len(v) == old(len(v)) + 1
{
    insert_at(mut v, lower_bound(v, x), x)
}
```

- `requires` is checked on entry and `ensures` on return. `result` is the returned value and `old(e)` is `e` on entry, for any type that is not linear.
- A plain clause must run in constant time and is checked in every build. A clause that loops, recurses or copies must be marked `audit`; it runs in `check`, tests, fuzzing and audit builds, which `wave build --audit` makes, with `--lib` too. Without it nothing of such a clause is in what is built. The split is visible, so nobody drops a contract to save a loop.
- A clause that runs is evaluated once, and a false one traps. No build flag turns it into a warning, repeats it, or lets the optimiser assume it.
- `all` and `any` quantify over a range, in audit clauses only.
- `changes a.balance` lists all that a function may change in its `mut` parameters. The compiler checks it against the body, so it costs nothing at run time. Without it, any part of a `mut` parameter may change. For a public function whose `ensures` speak of a `mut` parameter, `check` then lists each field of it that the body changes and no clause mentions: those claim to tell how the call leaves it, and leave that out. Where no `ensures` speaks of the parameter, `mut` in the signature has said that it changes.
- Arithmetic on integers inside a clause is done in 128 bits, so `ensures result == min(a + b, max_i64)` means what it says even when `a + b` does not fit. A clause that needs more than 128 bits traps.
- Contract expressions may not fail or need anything but `alloc`. They run with a step limit. Contracts are not checked while another contract is being evaluated, so a spec may mention its own function.
- An `invariant` may mention only private fields, since everyone could break one about a `pub` field (`E0608`). It is checked when a public function of the module builds the type, returns it, or finishes with `mut` access to it, on success, failure and cancellation: after the cleanup of a cancelled call, what it had as `mut` is looked at as after a failure. What it hands back or had `mut` access to is looked through: structs and enums, so also `option`, at any depth; not the items of arrays, lists, maps and pools, nor what a `box` holds, which `--audit` and tests look through. A check whose cost grew in silence with a size in a type is what this language does not do. What a `mutex` or a `dyn` holds is not looked at.
- `example` and `traps` lines run on every check. They are allowed on functions that are effect-free apart from `alloc`.
- Stateful tests go in `test "name" { }` blocks, and run on a simulated runtime with a virtual clock, seeded randomness, files in memory, see Files in a `test`, and a loopback network. They may use any effect.
- **A test that calls C** runs only compiled. `check` leaves it out and says how many there are, in one line that is no error, and as `calls_c` in records. It never starts C, since C may do anything on the machine of somebody who only asked for a check. `wave ci` runs these tests, and so does a program that `wave build --tests` makes. What Wave does in them is on simulated time and in memory all the same. An `example` calls C only where a package answers for it, see C in a package, and is then left out and run in the same way.

### Vacuity

A contract that says nothing is an error, not a comfort. No tool can decide this in general, so `check` does two bounded things.

- It rejects by shape: a constant clause, a clause that compares a thing with itself, an `ensures` that mentions neither `result` nor a `mut` parameter, and a clause that is true for every value of its types, such as `len(x) >= 0` or `n >= 0` for an unsigned `n`. Each part of an `and` is a clause here. The last shape is found from the smallest and the largest value that each side can have, so `n < 5 or n >= 5` passes.
- For functions that need at most `alloc`, it tries a fixed number of inputs, seeded by the definition's hash. A trap other than exhaustion, on inputs that `requires` allows, is an error. If no input satisfies `requires`, or none makes a clause false on a mutated body, the clause is reported as `untested`. It is never reported as good.

`check --mutate` breaks the body in small ways and reports which clauses and examples notice. A public function whose mutants all survive is reported as unspecified.

### Fuzzing

`check --fuzz` generates arguments, filters them by `requires`, and reports any broken contract, invariant or trap. It runs compiled code and replays failures in the interpreter. It prints a shrunk failing input with its seed, and leaves the expected value as a hole. Printing the observed value would turn a bug into an example.

### Proof later

Because references never escape, a `mut` parameter is just an old and a new value. A verifier needs no aliasing logic and no prophecy variables. `check --prove` is planned as an optional pass: range analysis first, then an automated solver. A proved check drops out of release builds and an unproved one stays. Proof is never required, and there is no `assume`.

- A proof may rest only on facts that hold in the same build: clauses that are proved or still checked there, and earlier checks that are still there. An unproved `audit` clause does not run in release, so nothing may be dropped because of it.
- A clause evaluated inside another contract is not checked, so it supports nothing either.
- The first targets are index checks, integer ranges and the `requires` of callees. Most `audit` clauses need loop facts or lemmas, and the tool does not promise them.
- A failed proof prints the `requires` or loop fact that would close it. That is a `semantic` fix, so an agent decides whether it is true.
- Limits are counted in solver steps, never seconds, and the solver version is pinned. Running out keeps the check, so an unstable proof costs speed and never breaks a build.
- `check`, tests and fuzzing keep proved checks on. One that fails there is a compiler bug.

## The agent interface

The tool speaks JSON. It answers one question per call, names code by definition and hash, and never requires a line number.

| Command | Does | May an agent run it alone? |
|---|---|---|
| `context FILE DEF --budget 4000` | Returns the body, the signatures and specs it uses, its types, its callers and the two nearest examples or tests that pass. The budget is in tokens of three bytes. The body always comes, and what does not fit is named | Yes |
| `edit` | Applies edits by definition | Yes |
| `check` | Checks what changed and everything that depends on it | Yes |
| `facts FILE DEF` | Lists possible traps, remaining runtime checks, frame and stack size or the reason there is no bound, the vector width of each loop or the reason it has none, effects by call path, and what an arm drops because another one moved it (`drops`). It runs Clang, which `check` never does | Yes |
| `explain CODE` | The rule, a failing example and a passing one. With the name of a module of the library, its types and the signatures of its functions, and for one written in Wave their contracts and comments too | Yes |
| `blocked DEF --reason …` | Records that a spec cannot be met as written | Yes; it counts as an outcome, not a failure |
| `accept` | Accepts a spec change or an authority request | No |

### Edits

```json
{"base": "h:9f2c", "ops": [
  {"op": "replace_body", "def": "bank.withdraw", "expect": "h:41ab", "text": "a.balance -= amount"},
  {"op": "replace_text", "def": "bank.load", "expect": "h:77d0", "old": "acct.id", "new": "a.id"}]}
```

- `expect` is the hash the agent last saw. A stale hash is refused, and the reply carries the current source.
- `old` must match exactly once. An edit that does not parse is not applied.
- A definition is named `geo.shapes.area` in the file that `import geo.shapes` reads, whoever asks. In the root its file's name is in front, such as `bank.withdraw` in `bank.wave`. `base` is one hash for all files of the program.
- `add_import` and `remove_import` take the `name` of a module, and with `"in": "geo.shapes"` they change that file, and otherwise the root.
- Plain file edits also work. Definitions are the unit of identity; text in Git stays the source of truth.

### Diagnostics

```json
{"schema": 1, "code": "E0312", "phase": "hold", "def": "bank.settle", "def_hash": "h:41ab",
 "anchor": {"text": "acct.id", "nth": 1}, "display": {"line": 41, "col": 9},
 "message": "`acct` is held by `with mut a = acct`",
 "because": [{"def": "bank.settle", "text": "with mut a = acct", "why": "mut hold until its block ends"}],
 "fixes": [{"class": "semantic", "ops": [{"op": "replace_text", "old": "acct.id", "new": "a.id"}]}],
 "omitted": 0}
```

- `display` has a `file` too where that is not the root, and for every finding of a whole package. A finding in a dependency has a `package`, such as `"png 1.5.0"`: what is quoted there is text of somebody else.
- As plain text, an error shows its line, and each fix that is an edit shows the line it would leave.
- One record per root cause, for every definition. A definition that fails to type-check hides only its own later phases, never another definition's.
- A type mismatch shows both types in full. A trap shows operand values.
- A hole `?` reports the expected type, the definitions that type depends on, and the values in scope that fit.
- Text that came from source or a dependency is tagged with its origin and marked as data. Compiler messages never contain a dependency's prose.
- Common habits from Rust, Go and Python are recognised and answered with the local spelling: `let mut x` with `var x`, `x as i64` with `i64(x)`, `Some(x)` with `some(x)`, `return Err(e)` and `raise e` with `fail e`. So are `f()?`, `let … else` and `while let`, with the `match` that takes the value out.

### Fix classes

| Class | Examples | Who applies it |
|---|---|---|
| `mechanical` | Formatting, unused imports of the library, a missing `from` with one candidate, a missing `,` at the end of a line, `await` where the signature has `suspend`, a `try` that is not needed, a needless `move`, the name of an only field, the `catch` that a `match` with `ok` and `err` needs, `mut` or `move` in front of a parameter, a shorter form that says the same (`longer`) | `check --fix` |
| `semantic` | `try`, `mut`, `move`, `copy`, `audit` | Suggested; the author chooses |
| `authority` | An effect on a public function, any effect above the package's ceiling, ffi, and every change to the manifest, grants or lockfile | Refused with `E0550` and the call path; needs `accept` |

Every change is tried before it is shown, also as plain text. One that leaves its error standing is left out. One that is refused right where it was made is not suggested at all, unless all that is missing then is an effect or an error in the signature.

An effect below the ceiling on a private function is `semantic`. This keeps approvals rare enough to be read.

What a private function begins to need, its callers need too. So the suggestion shows the whole change: every effect the function lacks, the same for each private caller, and the `await` at each call that can pause now. It names the callers, and the public functions that would need the effect too, which it leaves to their owner. `check --fix` makes none of it.

### The spec lock

`spec.lock` stores a normalised hash of every public definition's spec. The hash covers every function and constant body its clauses reach, except through the function being specified. So weakening `is_sorted` counts as weakening every contract that uses it. `check` prints the difference first, even when everything else fails.

| Class | Meaning | Gate |
|---|---|---|
| `strengthened` | New clauses or examples; nothing removed or changed | Passes |
| `weakened` | A clause, example or test removed; `requires` or `audit` added; a public signature changed, removed or made private | Needs `accept` |
| `unknown` | Any other change to a clause, or to a body the hash covers | Treated as weakened |

- **What is built.** `wave accept` writes `spec.lock` in readable lines, one for each part of a promise, and behind a clause the hash of the code that it calls. `wave check` of a package compares them and tells what is `strengthened`, `unknown` or `weakened`, and refuses nothing. While a package has errors, only those are shown. `wave update` and `wave publish` work out the promises of both versions from their source, and believe no `spec.lock` of somebody else.
- **What it has:** each public function, type, constant and interface in a module that others can import, with its signature, effects, failures and clauses, the fields that others see, the variants, what is derived, whether it stays out of isolates, and what a constant is. What nobody outside can see is no promise: an `invariant` is not in it, since it speaks only of private fields, and `changes u.src` with `src` private stands there as "something private of u". So it still promises that the public fields stay, and the name may change. An effect less is `strengthened`. Not in it: tests, since no user can rely on one, the C behind an `extern`, and the code of the library, which changes with `wave` itself.
- **`accept` is a plain step for now.** Whoever can run `wave` can accept. It makes a change of a promise visible in a review, and protects from nobody. The rest of this section, with the key, the protected branch, the hidden tests and the fuzz seeds, is not built.

The gate applies when work merges into the protected branch. Inside a working branch `check` reports the class and carries on, so an agent can refactor freely and a human sees one summary. `accept` is signed by a key that the authoring agent cannot reach. CI compares against the protected branch, and runs fuzz seeds and tests the agent has never seen. Visible examples are for guidance; hidden ones decide.

### Parallel agents

Work merges by definition. Two edits to different bodies merge without a conflict. A changed spec re-checks its dependents, and any other agent holding one of them gets a short message naming the change.

## FFI and the trusted base

The language has no unsafe construct, so unsafety belongs to whole components. A program built only from language source cannot read freed, uninitialised or out-of-bounds memory, and cannot race, unless a trusted component has a bug.

| Trusted component | Contains | Kept honest by |
|---|---|---|
| Runtime | `buf[t]`, allocator, executor, shared types, io, trap handler | A stated obligation per primitive; sanitizers; small size |
| Backend | Clang | C that avoids undefined behaviour by construction; differential tests |
| Checker | The rules in this spec | The Lean model; random programs; rejected-program corpus |
| FFI packages | C bindings and board registers | Listed in the manifest and accepted by the root application, which can also trust one with its C, see C in a package |

- `with mut free = lift(mut v, i) { … }` takes one element out of a slice while others move past it, as in a heap or an insertion. `lifted(free)` is that element, `free[k]` reads the list, and `pull(mut free, k)` moves the element at `k` into the free place, so that `k` is the free one. Each element is copied once, where a `swap` copies it three times. When the block ends by its end, a jump, a failure or a cancel, the element goes into the place that is free then. After a trap nobody sees the list again, except where C lent it. The free place still shows what was there last, so nothing in the list is changed through `free` but by `pull` (`E0205`), and `t` needs `order`, which nothing has that changes while it is only read.
- `buf[t]` is a fixed-capacity heap array that tracks which run of its places is initialised. It offers checked indexing, `push`, `pop`, `swap` and `pair`. `ringbuf[t]` is the same with `push` and `pop` at both ends: its first element may lie anywhere, and the last ones may come before it. Containers are written in the language on top of these two. `buf.from_vec(move v)` makes a full `buf` of a `vec`, and `vec.from_buf(move b)` a `vec` of a `buf`, both in constant time, because the elements stay where they are. Only what fits into 1 KB may be moved, which is why `from_vec` needs `alloc`. The places that a `vec` had left stay with a larger `buf` unused until it is freed, and `cap` does not count them.
- `vec.with_room[t](n)` makes an empty list that has room for `n` elements before it has to grow. Its `len` is 0, and `v[0]` traps. It promises nothing about a later `push`, which needs `alloc` as ever and may trap when memory runs out, and no program can ask how much room there is. A negative `n` traps. So does room that the system does not give in a compiled program, while the interpreter takes room only as it is filled.
- Only a package whose ceiling includes `ffi` may declare `extern "c"` functions, and every call to one needs `ffi`.
- An extern's effects are claims. They are shown as unverified in every report.
- C may call Wave only through an `extern fn`, which captures nothing. An extern may take a `mut` context value. It is held for the call and handed back to the callback, which may run only during that call. A callback that C keeps for later uses a `hook`, below. A trap in either ends the process.
- Board registers are owned values. `main` receives each peripheral once and passes it as `mut`, and `irq` holds whatever its handler was given, so a handler and `main` cannot both change one.

### Calling C

A call into C is the same machine instruction C itself uses. Tasks run on ordinary thread stacks, so there is no stack to switch, no wrapper and no copy.

```lang
type point = extern struct { x: f64, y: f64 }

extern "c" fn lib_norm(p: point) -> f64 needs { ffi }

extern "c" fn crc32(crc: c_ulong, data: slice[u8], n: c_uint) -> c_ulong needs { ffi }
    requires i64(n) <= len(data)

pub fn checksum(data: slice[u8]) -> u32 needs { ffi } {
    u32(crc32(0, data, c_uint(len(data))))
}
```

| Wave | C |
|---|---|
| `i32`, `f64` and the like; `c_char`, `c_short`, `c_ushort`, `c_int`, `c_uint`, `c_long`, `c_ulong`, `c_longlong`, `c_ulonglong`; `c_size` for `size_t` | The same scalar |
| `extern struct`, read or `mut` | `const` pointer or pointer, with C's layout |
| `slice[t]` of scalars or extern structs | Pointer only, and never null, even when empty. The length is its own argument |
| `string` as `cstr`, a type that only a parameter of an `extern "c"` has | The same bytes. A `string` keeps a zero after its text; one with a zero inside is refused. A `str` must be copied first |
| `cptr[db]`, where `type db = extern struct {}` | A pointer to an opaque C type. Two different ones do not mix |
| `cptr[c_char]` | A pointer to a `char`, as C gives text back. Nothing here reads through it but `string.from_c` |
| `option[cptr[db]]`, also as a field of an `extern struct` | A pointer that may be null |
| `cptr[stmt]`, where `type stmt = linear extern struct {}` | A pointer to something that has to be ended once, by a function that takes it by `move` |
| `mut option[cptr[db]]` | `db **`, a place where C puts a pointer |
| `option[cstr]`, `option[slice[t]]` and `option` of an `extern struct`, read or for the last also `mut` | The pointer that it has without the `option`, or null for `none` |
| `fnptr(…)`, only for the name of an `extern fn` that is not `pub` | A pointer to a function that C calls back, see Callbacks during a call |
| `mut s` and `hook.id[s]`, where `s` is the extern's one type parameter | `void *`, which C hands back to the function |

- **Headers are checked.** `wave build` compares every `extern "c"` and every `extern struct` with the headers, for the target that it builds for, and refuses each difference at the Wave type that is wrong. It looks in the headers that `wave.toml` lists and in those of C and POSIX. What none of them has cannot be compared, and is refused as well, but for a struct of the program's own (below). A function that a header has and nothing else does is `E0814`, after what the linker says of it: at the `extern`, or in `wave.toml` at the file of C that uses it. Clang decides all of it, with the options that also compile the program, and nothing is run. `wave check` runs no Clang, so it does not see this. Measured on an Apple M2 Pro, it adds about 0.1 s to a build that calls C.
  - A number has the kind, the size and the sign that it has in C, so an enum is the number that Clang takes for it. `c_char` alone is a `char`, since its sign depends on the target, and `i8` is a `signed char`. In a slice, a `u8` is any byte.
  - What is read has to be `const` in C, and what is `mut` must not be. `volatile` is refused.
  - An `extern struct` has the name that it has in C, or that of its `typedef`, and so have its fields. All fields are there. A pointer among them is an `option[cptr[t]]`, because C may leave null in it.
  - A `_` at the end is dropped where a word of Wave is in the way: the field `type` of C is `type_` here.
  - `cptr[t]` points to the type that the headers call `t`. If they have none, `t` is a name of your own, and stands for whatever it is used for first, and for nothing else. A `void *` takes and gives any pointer. **`const` is not compared here**, so C may be given a pointer to change that it only lent to be read.
  - A result has to be declared, even if nobody needs it. It may say that something failed, or have to be freed.
  - A constant of a `c_` type whose name is a number in the headers is that number.
  - A function that is only a macro, `static`, variadic, declared as `f()`, or called in a way of its own is refused, and so is one that takes or gives a struct by value. So are unions, fields of a few bits, and arrays without a length. A small C file in `sources` can stand in between for each of them.
  - An `extern struct` that only exports pass on is the program's own. It stands in the header that `--lib` writes, and is not looked for in any other. One that nobody passes on is compared if a header has the name.
  - An `extern struct` that no header knows is the program's own as well, if C takes a `void *` wherever it goes, as `qsort` does: then C promises nothing about what lies there. This holds for each `extern "c"` that takes it and for each function that one calls back. In a struct of a header, behind a pointer to anything else, or in a `slice` that C hands over, whose length would count what C does not know, it is refused (`E0812`).
  - A wrong length, a wrong pointer and a wrong idea of who frees something are not seen. No header says these.
- **In a program of several files** each file may declare C, and all of it is compared with the same headers: those that the `wave.toml` in the folder of the root lists. A difference is shown in the file that it is in.
  - C knows no modules. `points.spot` is the `spot` of C, and `points.spot_far` is its `spot_far`. A binding is therefore best one file with everything `pub`, which others import.
  - Two files that declare the same function have to use the same words for it, but for the modules in front of types. Types that stand for the same name in C are `linear` in all files or in none. Anything else is `E0813`, also in `check`, because no header would show which one is right about what waits, what ends something and which lengths are needed.
- **Lengths must be stated.** An extern that takes a slice needs a `requires` that asks for length, such as `len(fds) >= 2` for `pipe`. Without one it is an error. Naming the length is not enough:
  - `len(p)` stands alone on the side of `>=`, `>` or `==` that must be larger, or in a conversion such as `c_ulong(len(p))`.
  - On the other side stands a constant above zero, or something that grows with what C is given: a whole-number parameter, such a field of a struct, an item or the length of another slice that is itself measured. So `i64(n[0]) <= len(to)` and `len(n) >= 1` measure the buffer of a function that takes its size through a pointer. `+` and `*`, division by a constant, taking away a constant, `min`, `max` and `abs` keep that. Nothing else does, and no parameter is taken away: `n - m` asks for nothing when `n <= m`.
  - The comparison is a whole plain clause or a part of an `and`. One under `or`, `not` or `if` need not hold, and an `audit` does not run in a release.
  - This shows that a length is asked for, not that it is the right one. `i64(n) / 1000 <= len(p)` passes.
- **What C makes has to be ended.** `type stmt = linear extern struct {}` makes `cptr[stmt]` linear, and with it all that holds one. So a statement that is not finalized, finalized twice or used afterwards is an error of `check`. Which function ends it is a claim of the binding, since no header says it:

```lang
type sqlite3 = linear extern struct {}
type sqlite3_stmt = linear extern struct {}

extern "c" fn sqlite3_open(path: cstr, out: mut option[cptr[sqlite3]]) -> c_int needs { ffi }
extern "c" fn sqlite3_step(s: cptr[sqlite3_stmt]) -> c_int needs { ffi }
extern "c" fn sqlite3_finalize(s: move option[cptr[sqlite3_stmt]]) -> c_int needs { ffi }
```

  - Every other function borrows it. `move` is for linear pointers alone, and a `linear extern struct` has no fields.
  - **A function that ends it only sometimes** cannot be written this way. `sqlite3_close` refuses while statements are open, and then the connection is still there. Bind another function that always ends it, such as `sqlite3_close_v2`, or put a small C function around it that does.
  - **A pointer that is only lent** as a result, such as the connection that `sqlite3_db_handle` finds for a statement, must not be ended. It gets a type of its own, `type lent_db = extern struct {}`, which a function that ends the other one does not take. How long it may be used, nobody checks.
  - What a pointer needs to stay alive is not checked either: a statement may be used after its connection was closed.
  - An extern that takes one by `move` may not need `suspend`. A task can be called off before the call begins, and then nobody would have ended it.
- **What may be absent.** `some(name)` as an argument for C only lends `name`, so nothing is moved or copied. Only the parameter of an extern can have such an `option` of a view. In a clause the slice is meant itself, and `len(data)` is 0 if it is `none`. So a C function that is told of a length gets null only together with a length of 0.
- **A place for a pointer.** C gets the address of a `mut option[cptr[db]]`, and what it leaves there is `none` if it is null. If `db` is linear, the place must be `none` before the call. Otherwise the program stops, because the pointer in it would be lost. Many functions of C put something there although they fail, so look at the place and not only at the result.
- **C integer sizes** differ between targets. Converting to or from `c_ulong` and the like therefore needs `ffi`. A clause may do it when its function needs `ffi`.
- **What still costs.** A `requires` clause and a checked conversion such as `c_uint(…)` run before the call, unless Clang can see they hold.
- **Null is never hidden.** If C gives back null where the result is no `option`, the program stops.
- **Text from C** is not a `string`: it may be null, may not be UTF-8, and belongs to C. `string.from_c(at, limit)` copies the text that `at` points to into an `option[string]`. It gives `none` if the bytes are no UTF-8, or if there is no end within `limit` bytes, and never reads past the first zero or more than one byte behind the limit. Null cannot get there, because a `cptr` is never null. That there is text at all, and that it is still there, is what C promises, so the call needs `ffi`. The build checks that the pointer leads to a `char` or `unsigned char` in C.
- **What an extern may not say.** It has no `fails`, `from` or `changes`, since nothing could check them. Its only type parameter is the `s` that ties a function to what C hands back to it, and it has no bound.
- **C that waits.** An extern that needs `suspend` is called with `await` and runs on a helper thread, so it cannot stall other tasks. There are at most 64 of those, and further calls queue for one. A call that has begun cannot be cancelled: the task waits until it returns, and what it lent to C stays in place. The `core` profile has no spare thread, so such an extern is an error there. An extern that does not say `suspend` runs on the thread of its task, also if it waits there, for a disk, a lock or another machine: until it returns, no other task of that thread goes on. Nothing finds this, so whoever binds a function that may wait says `suspend`.
  - **It holds C's objects as if it changed them.** Calls that wait can run at the same time, and nothing says that C may have one object in two of them. So where an argument is a `cptr` that is owned once, or has one inside, such a call wants what a `mut` parameter wants: a `var`, a `mut` or your own (`E0205`, in a closure `E0206`), and nothing else holds it until the call is back (`E0312`). Such an extern is no value, since the type would not say this (`E0806`). Plain bytes and text that are lent to be read are no objects of C and can be in several calls. A `cptr` that is not linear is copied freely, and the rule does not follow the copies: that is for whoever binds the library, who binds such a library with a `linear extern struct`. It makes no other promise about C: two objects may share something inside C. A package that knows that a call only reads says so, see `shared`.
- **C that keeps a pointer** after the call breaks the rules. Nothing can detect that, so it is the binding author's duty.

### Callbacks during a call

An `extern fn` without `pub` is for C to call. Here it is called only until the C function that got it returns.

```lang
type lap = extern struct { seconds: f64, runner: i32 }

extern "c" fn qsort(base: mut slice[lap], count: c_size, size: c_size, order: fnptr(lap, lap) -> c_int) needs { ffi }
    requires i64(count) <= len(base)
    requires size == 16

extern fn sooner(a: lap, b: lap) -> c_int {
    if a.seconds < b.seconds { -1 } else if a.seconds == b.seconds { 0 } else { 1 }
}
```

- **What C may give it.** Numbers, `bool`, an `extern struct` without a pointer inside, read or `mut`, a pointer of C as `cptr[t]` or `option[cptr[t]]`, and a `slice` of numbers or such structs, read or `mut`. In C a slice is a pointer and, right behind it, its length as a whole number of 64 bits. Null for a struct, null for a slice that is not empty, and a length that no list has, end the program. What C gives lasts for the call.
- **What it gives back** is a number, a `bool` or nothing. It does not wait, fail or have type parameters, and its `requires` runs as in any call.
- **A context.** With `[s]` an extern takes one `mut` value and a function whose first parameter is `mut s`: `extern "c" fn each[s](f: fnptr(mut s, i64), with_: mut s)`. The caller lends the value for the call. C gets a number for it and not its address, so it cannot reach it in any other way. The program ends if C uses that number after the call, while the value is in use by a callback further up the stack, or on another thread than that of the call. The function may call C with a context of its own. An extern that needs `suspend` runs on another thread, so it takes no context.
- **Its name goes only to C.** `sooner` stands as the argument for a `fnptr` of an extern, or for `hook.new`, and nowhere else: not in a variable, a field, or an `if`. So it is there for no longer than the call, and nobody but C gets it. The program may still call it by its name. A function that is no `extern fn` cannot be passed to C.
- **Effects.** The `fnptr` in an extern does not say what the function needs. Whoever passes `sooner` needs what it needs.
- **C comes back the way it went.** It must not leave a callback with `longjmp` or an exception, since then nothing that the callback had is freed and no `defer` runs. A context shows it: the program ends when the call that lent it returns. A state of a `hook` stays in use, so C gets the `else` value from a `mut` handler from then on, and the program ends as for a handler that never returns. A callback without either leaves no trace, and nothing notices it.
- **The header is checked** for the function's type too. `void *` matches a slice only if its items are bytes, since nothing says what else a length counts. A callback that is variadic, that is called in a way of its own, or whose parameters C does not name is refused.

### Callbacks that C keeps

Window systems, audio drivers and event loops store a callback and call it later, from any thread, sometimes after they were told to stop. A `hook` makes that safe. C is given a number, never a pointer.

```lang
type layout = struct { boxes: vec[rect] }
type key_event = extern struct { code: i32, down: i32 }

extern fn on_hit(ui: mut layout, x: f64, y: f64) -> i32 else -1 {
    find_box(ui.boxes, x, y)
}

extern fn on_key(out: channel.sender[key_event], e: key_event) needs { par } else {} {
    _ = offer(out, e)
}

extern "c" fn win_on_hit[s](w: cptr[window], f: fnptr(hook.id[s], f64, f64) -> i32, ctx: hook.id[s]) needs { ffi }

fn attach(w: cptr[window], ui: move layout) -> hook[layout] needs { alloc, ffi } {
    let h = hook.new(move ui, on_hit)
    win_on_hit(w, on_hit, hook.id(h))
    h
}
```

Passed to C, `on_hit` takes the number in place of `ui`. The compiler writes the lookup.

The hook owns the state. The first parameter of the handler is that state, and its mode decides what may overlap:

| Handler takes its state | Runs | Use it for |
|---|---|---|
| `mut` | Alone. If the state is in use, on another thread or further up the same stack, C gets the `else` value at once | Questions C needs answered now: hit tests, menu checks, filling an audio buffer |
| By read | Together with other reads, on any thread | Events. The state is a `channel.sender`, and the event becomes data for the program's own loop |

- **A handler takes no mutex,** see Mutexes.
- **`else` is required.** It is what C gets when the hook is closed or its state is in use. Nothing waits, so nothing can deadlock. The value is known when the program is built: it may use constants, and no parameter and no call.
- **The program reaches the state** with `with mut ui = hook.state(h) { … } else { … }`. While that block runs, every handler of this state answers with its `else` value, also one that only reads. The block may wait.
- **Closing.** `hook` is linear, and `hook.close(move h)` ends it. It never waits. If a callback is running, the last one out frees the state. C may keep the number for ever: every later call is refused. When the program ends, it waits for handlers that are still inside. After 5 seconds it traps, since what they use is about to go.
- **Numbers are not reused.** Each holds a slot and a generation. The table of slots is never returned to the system, so an old number reads a valid slot, finds a newer generation and is refused. A slot whose 2^40 generations are used up is not used again. There may be 16 million hooks open at once.
- **Types.** `s` ties the function to the state in the extern's signature, so a handler cannot be registered with another handler's state. One hook may serve several handlers with the same state. If C mixes up two numbers all the same, the program ends.
- **What the state may be.** Anything another thread could be given: no references, no linear values, no `dyn`, no `signal` and no `channel.receiver`. An `atomic` may be in it. A handler captures nothing, may not `suspend`, and touches only its state and arguments. It takes from C what a callback during a call takes, and gives back the same.
- **Threads of C.** A handler may use the heap, print, and start a `par for` on whatever thread it is called. It knows where the stack of that thread ends, and traps before. A trap ends the process.
- **Waking tasks.** What a handler offers wakes the task that waits for it, on whichever thread that runs. While a hook with a `channel.sender` in its state is open, or a handler is still in it, C may wake any task, so no deadlock is reported. A library refuses such a hook with `E0001`, since its tasks last only for the call of an export.
- **Lost events.** An event that arrives while a `mut` state is in use is dropped. So `check` warns about a `mut` handler with no result, and suggests a `channel.sender`. `offer` never waits, and returns false when the channel is full.
- **The first thread.** On macOS only the first thread of a process may use windows. So there `main` runs on that one in a program that C calls back, with a stack of 512 MiB that `wave build` asks for. In C that `-o FILE.c` wrote it is what the linker gives.
- **`fork`.** A child has only the thread that forked, and its memory was copied while other threads of the parent went on, so a state may be half changed there. In a child, each hook made before the fork therefore counts as closed: C gets the `else` value, `hook.state` takes its `else`, and the state is never freed. Hooks that the child makes work, and so does a context that is lent for the call in which C forked.
- **Tests.** Interpreted, there is no C to call back. A `test` calls a handler by its name, with a state of its own, and uses `hook.new`, `hook.state` and `hook.close` as the program does. In a test compiled with C a handler may be called back on the thread of the test. On any other thread it traps.
- **Cost.** About 10 ns a call, for one atomic step on entry and one on exit. That is measured on an Apple M2 Pro with `experiments/hook/calls`: 10 to 14 ns for a hook as for a lent context, 1 ns for a function without either, 2 to 3 ns for a hook that is closed. Reads on four threads at once hinder each other, at about 100 ns.
- **Left to the binding.** An API with no context argument, an Objective-C delegate or a block needs a small C file that stores the number. The `core` profile has no hooks, since interrupts do that job.

Parallax, a user interface framework in Rust, does the same by hand: it takes each callback out of a lock, runs it, puts it back, and passes a display number instead of a pointer to a display link that cannot be stopped safely.

### Where Wave's promise ends

Wave answers for its own code, and for what crosses the border as the sections above say. It answers for nothing that C does. C can write anywhere, free what is in use, keep a pointer too long or end the process, and no check of Wave runs inside of it. After C wrote where it should not, nothing that this document says of the program holds. `wave build --sanitize` looks for that in the C that it compiles.

What Wave does is tell which side it was. A crash says so after whatever C said itself, which is never changed:

```
png.wave:88:9: crash: SIGSEGV at the address 0x10
    inside of C: `next_row` calls `png_read_row` of libpng16.16.dylib here
    Wave checks nothing in there
    `wave build --sanitize` looks for what C does wrong
```

- **Which crashes.** SIGSEGV, SIGBUS, SIGILL, SIGTRAP, SIGFPE and SIGABRT. The exit code and the report of the system stay as they are, and a handler that was there before the program began gets the signal afterwards. One that somebody sent from outside, or may have, is passed on without a word.
- **What it says is what the stack shows:**

| The innermost function that Wave knows | It says |
|---|---|
| A call of C | Inside of C: the call, its place, the library if the system loaded one, and the address |
| Code of Wave | In code of Wave. C may have damaged memory before. If not, it is a mistake in `wave` |
| Code of Wave that C called back | The same, and that C may have given it what is not there |
| None | C made the thread, hides who called it, or damaged the stack. A library says nothing |
| The stack makes no sense, or what is known of the calls was written over | That nobody can tell. A library says nothing |

- **Without any C** in the program a crash is a mistake in `wave`, and it says that.
- **A full stack** of the program is a trap, also when C filled it, and it names the call if that is not too many frames away. On a helper thread that C runs on it is a crash like any other. A thread that C made has no second stack to say anything on, so on Linux nothing is said there.
- **What it costs.** Two marks around each call of C note its addresses in a table. A mark is no instruction, but Clang cannot let C return past one, so a call that is the last act of a function that is not opened takes 0.3 ns more. Clang turns functions such as `sqrt`, `memcpy` and `strlen` into instructions and moves them. It would not do that past a mark, so where it knows them, which is not under Apple's names, they have none. A crash there counts as one in code of Wave, and the message lists those that take pointers.
- **What it cannot see.** C that calls `exit` ends the program, and nothing is added. C that takes away the handler of a signal has the word, and so has Apple's check for a stack that was written over. Where C has blocked the signal, Linux ends the program itself, and an `abort` with SIGABRT blocked says nothing either. That memory was freed twice is not told from other damage. With `-flto`, which `wave build` never uses, it may name Wave where it was C. Under the address sanitizer that one speaks.
- **A library** is in a process that is not ours, so it listens to nothing until the program asks for it. The header has `NAME_tell_crashes`, which takes nothing and may be called more than once, from any thread. From then on a crash inside of the library is told as above.
  - Whoever listened before hears of every crash afterwards, and may get the program over it, as Go does with a null pointer of its own. So the report of Go and that of Python's `faulthandler` still come.
  - It says nothing of a crash outside of it. Of two libraries that are both asked, the one speaks that it was in. If one of them called the other through C, both do, since both have a call of C on the stack.
  - It says no function for a crash in code of Wave, and a full stack is a crash like any other, told only on a thread that has a second stack for signals.
  - The program should ask before other threads can crash, and not take the handler away again.
  - A library has the marks and the table whether it is asked or not: 48 bytes for each call of C and the names in it, and about 7 KB that tell. A call of C that is the last act of its function takes the 0.3 ns there too. With `-dead_strip` Apple's linker leaves out of a program what it does not use of all this; on Linux it stays.

### Calling Wave from C

`pub extern fn` makes a function that C can call. `wave build --lib` writes a static library, a shared library and a C header, so any language that can call C can use it.

```lang
type stats_err = copy enum { empty, too_long } derives eq

type counter = struct { total: i64 }

pub extern fn mean(v: slice[f64]) -> f64 fails stats_err {
    if len(v) == 0 { fail empty }
    sum(v) / f64(len(v))
}

pub extern fn counter_new() -> box[counter] needs { alloc } { box counter(total: 0) }

pub extern fn counter_add(c: mut counter, n: i64) -> i64 {
    c.total += n
    c.total
}
```

In a library named `stats`, the header then contains:

```c
int32_t stats_mean(const double *v, int64_t v_len, double *out);
stats_counter *stats_counter_new(void);
int64_t stats_counter_add(stats_counter *c, int64_t n);
void stats_counter_free(stats_counter *c);
```

| Wave | In the header |
|---|---|
| Scalars, `c_size` as `size_t`, `extern struct` | As in Calling C |
| `slice[t]` | A pointer and a length. A length that is negative or stands for more than 2^62 bytes, or a null pointer with a length above zero, traps |
| `fails e`, where `e` is a `copy enum` whose variants carry no data | The function returns an error code, with 0 for success. The result goes through a last `out` pointer |
| `box[t]` | As a result: an opaque pointer that Wave owns, with a generated `_free` function, which does nothing with a null pointer. As a `move` parameter: Wave takes it back |
| `t` or `mut t`, for a type returned in a `box` | The same opaque pointer, lent for the call. The function cannot free it. `mut box[t]` is not allowed |

Nothing else may appear in an exported signature: no generics, closures, `str`, linear values or returned references. Text arrives as `slice[u8]` and is checked by the function. `E0804` names what C has no way to say, among it:

- An `extern struct` as a result. The export takes a `mut` one and fills it in.
- `cstr` and `cptr`, also as a field of an `extern struct`, since nothing says how long what they point to lives, or who ends it where the type is `linear`. A type of the program can hold a pointer, and C gets that in a `box`. A `linear` one cannot go into such a `box`, since C may forget to give it back. So an export that opens something also ends it.
- An `option`, since in a header a pointer that may be null looks like any other.
- A `box` of what needs none: a number, an `extern struct` or an error without data. Nor of a type with type parameters.
- An `extern struct` with type parameters, or one that holds such a struct.
- More than one error type, or one whose variants carry data.

In a program of several files the library exports what the root does. A `pub extern fn` of any other file is an ordinary public function, though its signature follows the same rules. The types in an exported signature may come from any file, and have the name of its module in front in C as in Wave: a `box[shapes.square]` of the library `stats` is a `stats_shapes_square *`. A struct from another file, and what is in it, has only `pub` fields, since C sets them all and no invariant could be kept.

A null pointer where a struct, an object or the place of the result should be traps, and so does a clause of the export that is false. Each of these traps names the export. What a trap does is said below.

- **Cost.** The call is an ordinary C call. The task context that Wave functions normally receive is a small value on the export's own stack, so two C threads never share one. An export that does not use it pays nothing.
- **No setup.** The library has no start function, and installs no signal handlers unless it is asked to tell of crashes (see Where Wave's promise ends). The allocator and the hash seed start on first use.
- **Names.** Every symbol starts with the library's name. Until there are packages, that is the name of the file, or that which `-o` gives: `-o DIR/NAME` writes `libNAME.a`, `libNAME.so` or `libNAME.dylib`, and `NAME.h`. It has only small letters, digits and `_`, and begins with a letter. An export `stats_mean` of the library `stats` is not called `stats_stats_mean`. Two things that would have one name in C are refused with `E0805`, among them `trap`, `on_trap`, `last_trap`, `trapped`, `tell_crashes` and `ok`, which are kept for every library. A parameter or field whose name means something in C or C++ gets a `_` at its end in the header. Each library is linked into one object with its other symbols made local, including the runtime and bundled C, so two Wave libraries can share a process. Hiding alone was not enough: in a test, two plain archives shared one runtime's state (`experiments/twolibs`).
- **C of its own.** The C files that `wave.toml` lists go into both libraries, and nothing of them is seen from outside, even if they ask for it. So a program may have a function of the same name, and neither takes the other for it. They may not run code before `main`, as in a program.
  - A library of the system is linked into the shared library. Whoever links the static one has to name it again: `wave build` says so, and so does the header, such as `-lsqlite3`.
  - The shared library has to find all that it calls, in its own C, in that of the system or in what `wave.toml` names. A function that the program around it should supply is missed there, and the build fails.
  - No name that the library shows may be one of its own C, or of a header that the build reads: a `sqlite3_open` of our own would take the place of the real one in the whole process. That is `E0805`, and `-o` gives the library another name.
- **Processors.** `--lib` builds for the oldest processor of its target by default, since there is no startup check. A library built for several chooses on the first call; 0.3 refuses that with `E0001`, and `--cpu` takes one.
- **Stable.** The numbers of an error are those of its variants in order, from 1 on. Exported signatures, struct layouts and error numbers are in `spec.lock`, once there is one, so a change that breaks C callers needs `accept`.
- **Waiting.** An export that needs `suspend` blocks the calling thread until it is done, as `main` does. Several threads may do so at once, each with tasks of its own, and 1,024 is the most of those that wait for something outside. What C keeps holds no signal, no end of a channel and, if the program has tasks, no `dyn`, since those belong to the tasks of one call (`E0001`).
- **Threads.** The library knows none of the threads that call it. What it keeps for one is given back when that ends. The helpers of a `par for` and of files are its own, stay for the next call, and take no signal that is meant for the process. `await par for` and `proc` below an export are refused with `E0001`.
- **Stack.** The stack belongs to the caller. An export that can recurse, or that calls C, which may call Wave again, looks up where the stack of its thread ends, and traps before that. On a stack that the system does not know, such as that of a fiber, only the calls are counted.
- **`fork`** leaves a child that can use the library, and has helpers of its own. It must not come from C that Wave has called.
- **Traps.** One in an export that says `fails` and does not wait ends that call alone: C gets the number `stats_trapped`, which is -1, and the process goes on. In any other export a trap ends the process with the exit code 101, since a `double` or nothing at all cannot say that something went wrong. The header says of each function which it is.
  - **What happened** stands on stderr either way. `stats_last_trap` gives the record of the last trap of this thread that C got a number for: the message, the file, the line and the column. A hook that `stats_on_trap` takes is called with it for every trap, on the thread that trapped. A hook that traps ends the process at once.
  - **What is lost.** The memory that the call held is never freed, and there is no bound on how much that is: whoever expects many traps in large work puts that into an isolate, which gives everything back. An object that the call was changing may be half changed, so nobody gets it any more: a later call with it traps, and to free it does nothing. One that was given for good is gone. A list or an `extern struct` that C lent as `mut` may be half written. A hook whose state the call was using answers with its `else` value from then on. All other objects are as they were.
  - **With a mutex.** An export that needs `lock` ends the process at a trap, also if it says `fails`, since the mutex would stay held for the calls that follow.
  - **`par for`.** A trap in one item lets the others end the item that they are at, begins no more, and then ends the call.
  - **C in between.** A trap never leaves a function of C, which may hold locks. One in a function that C calls back ends the process, also when an export that says `fails` waits for that C. If C calls an export that says `fails`, that call alone ends, and C goes on.
  - **The beginning.** The first call that needs memory, threads or files asks the system for what they stand on. If it refuses, the process ends with a message that says what was refused: no later call could do without it.
  - **Waiting.** An export that waits ends the process still, whatever it says, since what its tasks have open would stay open.
  - **Cost.** 3 ns for a call that says `fails` and may trap, on a Mac, and 1 µs for a trap besides its line on stderr. An export that says no `fails`, or cannot trap once its arguments are looked at, has the same machine code as without all this. If it takes an object that some other export may leave half changed, it looks at one flag for that.
- **The caller's duties.** C must pass valid pointers, must not overlap a `mut` argument with another, must not use a freed object, must not touch one object from two threads at once, must not call an export from a signal handler, must not change the environment while an export reads it, must not call back into Wave with an object Wave is still using, and must not throw C++ exceptions through Wave. Builds with sanitizers catch many of these, and nothing catches them all.

An `extern fn` without `pub` is for callbacks: C can call it only if it is passed to C, see Callbacks during a call and Callbacks that C keeps. A library may have both.

### Backend obligations

- Clang is the only supported C compiler. The output is C11 plus its overflow built-ins. A chip Clang cannot target is not supported.
- Mutable arguments never overlap anything else, so they are emitted as `restrict`.
- Checks come before the operation they guard. Order is fixed through temporaries.
- C is compiled with `-fno-strict-aliasing`, `-ffp-contract=off`, `-fno-finite-loops` and, where it is not to be checked, `-fwrapv`. Without `-fno-finite-loops`, Clang deleted an endless loop and returned a wrong answer.
- Any function that can recurse, directly or through a function value or `dyn`, checks a stack limit on entry, on every target. Guard pages are a second line of defence where an OS provides them.
- The task context is passed as a parameter, not kept in thread-local storage.
- **Memory.** Whoever frees a block says how large it was made, so nothing stands in front of it. Up to 1 KB there are 24 sizes, cut from slabs of 64 KB that all threads share. A thread keeps free blocks of each size for itself, at most 8 KB at first and 256 KB once it has often come for more, and gives them back when it ends, so it does not matter which thread frees a block. Empty slabs go back to the system, all but as many as are in use, or 4 MB. Larger blocks come from the system's heap, and on Linux start on a cache line, but for a list that grew past 1 MB in place. On macOS one of 4 MB or more moves whenever it grows, since the system would keep the pages of those that `realloc` has made longer: 1 GB of them was seen. Memory that C allocated or will free is never among these.
- **On Linux with glibc** a program keeps up to 64 MB of what large blocks gave back, unless it calls C. That halves the time of a program that makes and drops many lists, and holds 69 MB after a peak of that size where it would hold 7. It never holds more than it once had.
- A program made to be checked takes every block from `malloc`, where the sanitizers see it, and stops when a block is freed with another size than it was made with.
- An enum of two variants, of which one holds nothing and the other a `box`, has no tag: the box is null for the first. So an `option[box[t]]` is one pointer.

## Modules, packages and builds

- A file is a module and a directory with a manifest is a package. Importing runs no code. Files of one package may import each other in a circle, and packages may not.
- `import geo.shapes` reads `geo/shapes.wave`, see Programs of several files. A package is found from any file in it: it is the nearest folder above with a `wave.toml` that has a `[package]`.
- A constant is a literal, an aggregate, or a call that is evaluated at compile time. The source is ASCII outside strings and comments, and characters that nobody sees are refused.
- Dependencies are pinned by content hash. A manifest states minimum versions, and the build uses the smallest set that satisfies all of them. There is no solver, and a new release changes nothing until someone asks.
- An unknown package name is an error. The tool never suggests a similar name or installs one, because agents invent names and attackers register them.
- A build is a function of source, lockfile and target.

### Programs of several files

`wave` is given one file, the root, and reads every file that its imports reach, each once.

```lang
import geo.shapes                          // the file geo/shapes.wave
import list

fn main() needs { alloc, io.term } {
    var l = list.new[shapes.square]()      // a type and a function of another file have its name in front
    add(mut l, shapes.square(side: 3))     // found in `list`, through the type of `l`
}
```

- `import a.b` names the file `a/b.wave`, from the folder of the root, or in a package from the folder of the package, also where an imported file says it. The file must lie in that folder when links are followed, and be named with the same letters (`E0903`). A file that is not there is `E0101`, with the path that was tried.
- The importing file calls the module `b`. So two imports with the same last part are an error, and so is a file called like a module of the library, whichever was meant (`E0902`). A variable called `b` hides the module.
- The program's modules follow the rules of the library's, see Types of a module: `shapes.square` for a type, `area(s)` for a function whose first argument has a type of that module, `shapes.unit()` for every other. A type or an interface called like its module has nothing in front: the `tree` of `tree.wave` is `tree`, and the importing file has no other `tree` (`E0102`). Constants are written with their module too.
- A name that a file uses with a module in front needs that import. A call through the type of its argument does not.
- Only what is `pub` can be used from another file (`E0127`). A private function never clashes with one elsewhere. Values of a private type may be given out by a `pub` function; other files can keep and pass them on and cannot name the type.
- An `impl` in the module of its type adds to the namespace of that type. Any other, such as one for `i64`, gives its methods only to the module of the interface and to files that import that module (`E0101`). So no file changes what a call in another one means.
- The variants of an enum are as public as the enum. Only those of the file's own types and of the language are written alone where nothing tells the type.
- **Files may import each other in a circle,** the first file too, which another one imports by its name. The files of a circle are still files of their own: a private name stays private to its file, and there is no module that lies in several. Neither the order of the files nor the order in which they are found changes what the program does. What needs an order keeps one, and is refused if there is none: constants that need each other (`E0615`) and types that hold each other without a `box`, a `vec` or an id in between (`E0104`). Packages do not use each other in a circle (`E0901`).
- `main` counts only in the root, and a library exports only what the root does, see Calling Wave from C. `check` of the root checks every file and runs all examples and tests. Any other file can be checked as a root of its own. Outside of a package its imports are then looked for from its own folder.
- A finding and a trap name the file they are in. `check --fix` and `edit` change every file concerned or none.

| Profile | Standard library |
|---|---|
| `core` | `option`, `result`, `array`, `slice`, `str`, `embed`, `span`, `bytes`, `bits`, `binary` without what adds to a list, `whole`, `checksums`, `simd`, `atomic`, `signal`, fixed `nursery` (not built yet, `E0001`) and `channel` |
| `heap` | `vec`, `map`, `store`, `pool`, `string`, `box`, `dyn`, `blob`, `isolate`, `heap`, `deque`, `lists`, `parallel`, `set`, `bitset`, `sorted_map`, `encodings`, `json`, `csv`, `deflate`, `zip`, `tar`, `paths`, `url`, `pattern`, `template`, `lines`, `http`, `websocket` |
| `os` | `fs`, `folders`, `dates`, `log`, `flags`, `mime`, `net`, `term`, `clock`, `rand`, `sample`, `env`, `proc`, `mutex`, threads |

Maps iterate in insertion order and hash with a random seed that nothing can observe.

### Building

`wave` is one tool, and it ships with one fixed version of Clang. A project has a settings file, `wave.toml`, which holds facts and no logic. There is no makefile and no build script.

| Command | Does |
|---|---|
| `wave new NAME`, and with `--lib` | A folder with a program, or with a package for others |
| `wave new shop --from ../web` | Starts with an example of the package in that folder; `--example` says which, if there are several |
| `wave run`, `wave build` | Run and build. Without a file they take the `main.wave` of the package. `wave run -- ARGS` hands arguments to it |
| `wave check` | Every check in this spec, without running Clang on the program. Without a file it checks the package: `main.wave`, the front, every file that these do not reach, each as a root of its own, and `examples/` |
| `wave add`, `wave remove`, `wave update` | Change dependencies; new effects are shown before anything is accepted |
| `wave accept` | Writes `spec.lock`, see The spec lock |
| `wave ci` | All that has to hold before work is merged, see On a build server |
| `wave outdated` | Lists newer versions of the dependencies, and those in use that their author withdrew. Ends with 1 if one of them is unsafe |
| `wave vendor`, `wave cache` | Copy the dependencies into the project; show or empty what is cached |
| `wave publish` | Checks the package, works out its next version and makes the tag |
| `wave build --lib FILE -o NAME` | Builds a static and a shared library and a C header from the exported functions |
| `wave cc` | Acts as a C compiler, for any supported target |
| `wave bind zlib.h` | Reads a C header with Clang and drafts the `extern` declarations |
| `wave fmt` | One format, with no options |

```toml
[package]
name = "png"
version = "1.5.0"
toolchain = "0.4"
needs = ["alloc", "ffi"]
public = ["png", "png.chunk"]

[deps]
bytes = { git = "https://example.com/bytes", version = "1.4", needs = ["alloc"] }

[c]
library = "z"
headers = ["zlib/zlib.h"]
sources = ["zlib/*.c"]

[target.linux-x64]
cpu = ["x86-64-v3", "x86-64-v4"]
```

Not built yet: a `[target.…]` table is refused (`E0001`). `--cpu` names processors for one build.

### What a package looks like

```
png/
  wave.toml        facts about the package, and the ceiling of each dependency
  wave.lock        the exact content of every dependency, and its public effects
  spec.lock        what the package promises to others
  png.wave         the front: what others get with `import png`
  chunk.wave       a module of its own
  examples/        programs that use the package as any other user would
```

- **`[package]` says** the `name`, the `version` with three numbers, the `toolchain`, which is the version of `wave` that it is written for, and `needs`, the ceiling. All four have to be there. `calls` may say how deep calls go in this program, see What traps. An older `wave` refuses it, and a newer one takes it, since versions add. The name follows the rules for a module's, and none is called `main`.
- **The ceiling** holds for every function, private ones too, and for every `extern`. What is above it is `E0550`, with the calls that lead there. Tests have no ceiling, since they run without the world, and neither have examples, which nobody gets with the package. `io` allows all that begins so.
- **The front** is the module with the package's name. A program has `main.wave`. A package may have both, and then it is a tool that can also be imported.
- **Three kinds of import look the same.** `import fs` is the library, `import chunk` a file of the package, `import png` a dependency. If one name could mean two of them, it is an error, and the file or the dependency is renamed. No order decides (`E0902`).
- **Others see the front only,** and the modules that `public` lists, as `import png.chunk`. What such a module shows in a public signature must come from a module that others can import too, so nobody gets a value of a type that they cannot name (`E0129`). What `public` does not list is private to the package (`E0127`).
- **Tests stand beside the code.** `wave check` also checks `examples/`. An example cannot reach what is private, so it shows whether the package can be used at all. It may import whatever the package depends on.
- There is no folder that must be there, no list of files, and no setting that changes what the code means.

### Dependencies

- **A dependency has two ceilings:** its own `needs`, and those that `[deps]` of its user lists. It is held to both, so the smaller one counts. What is allowed there holds for all that it brings along as well, so a program sees everything that comes in through the packages it chose. Its own ceiling does not hold for those: what they need more shows in their signatures, and it cannot call them without needing it itself.
- **Each says where it is and what it may do:** `bytes = { path = "../bytes", version = "1.4", needs = ["alloc"] }`. The name is that of the package. `version` is the lowest that will do.
- **A dependency is not changed from here.** `--fix` and `edit` leave it as it is, its remarks are not shown, and its examples and tests are not run: its author did that. An error in it is shown, since nothing can be built with it.
- **Packages do not use each other in a circle** (`E0901`).
- **`wave add ADDRESS [VERSION]` shows, then asks.** It fetches the package, by default in its newest version, and shows its version, its size, what it brings along and the effects of each. Nothing has changed by then. `--accept --allow alloc,io.fs.read` accepts it, with every effect named, and writes the ceiling into `wave.toml`. A package that answers for its C is asked about like an effect, with `--trust brotli`. This is an `authority` change, so an agent can prepare it and is not meant to accept it.
- **Accepting is a step and no lock.** Whoever can run `wave` can also write `--accept`, or change `wave.toml` with an editor. The step keeps an effect from slipping in unseen, and the change shows in `wave.toml` and `wave.lock` when somebody reviews it. It does not stop an agent that ignores the rule: the signature by a key out of its reach, see The spec lock, is not built yet.
- **`wave remove NAME`** asks nobody, since it takes something away, and with the last package that needs it goes the trust. `wave update` without a name brings `wave.lock` up to date after `wave.toml` was changed by hand, and `--accept` writes it.
- **Which versions.** `version = "1.4"` means 1.4.0 or a later one of the same line. Of each package and line the highest version that anybody asks for is taken, also when it is asked for by a version that is not taken itself. So no order matters, and nothing newer comes than what somebody asked for.
- **There is no install step.** `wave check` and `wave build` fetch what `wave.lock` names and nothing else, compare the content hash, and keep it once per machine. After that they need no network. They have no option that changes `wave.lock`: where it does not fit `wave.toml`, they stop and say which command brings it up to date.
- **Two packages side by side.** A dependency may have a `path` next to its `git`. The path counts while the package is built itself, and is ignored where it is somebody's dependency. One with only a `path` is for packages that lie side by side, and nobody can fetch such a package. No further file describes a group of packages.
- **Major versions are different packages.** 1 and 2 of one package may be in a program together, and their types do not mix: messages call them `png@1.image` and `png@2.image`. Before 1.0 the second number begins a new line, as the major one does later, so 0.3 and 0.4 are two packages. Both come in through different dependencies, since one `wave.toml` has each name once. This does not hold for a C library, of which a program has one.

### Addresses and content

An address belongs to somebody who may have bad intentions, and its content is data.

- **An address** is `https://…`, `ssh://…`, or a path on this machine that begins with `/`. It has only letters, digits and `/ . - _ ~ : @ +`, no password, and no part that begins with `-`. Any other way to a repository, `http` and `host:path` among them, is `E0810`. A package from elsewhere cannot name a path of this machine.
- **A version is the tag `v1.4.2`.** The package under it has to say the same version, and the name that `[deps]` calls it by.
- **`git` only carries.** `wave` has it fetch that one tag into an empty repository of its own and reads the files out of it one by one. Nothing is checked out, so hooks, filters, line ends, submodules and LFS have no part in it. The settings of git for the user and the machine do not count, and git asks nobody anything: a private package needs `ssh` with a key that an agent program holds. What it says is shown without control characters.
- **A package has only files and folders.** A link or a submodule is an error, not left out. So is a name that some system cannot have: a path has at most 200 characters of printable ASCII without `\ : * ? " < > |`, no part of it is empty, `.`, `..`, `.git`, or a name that Windows keeps for itself such as `nul`, and none begins or ends with a space or ends with a dot. Two paths that differ only in large and small letters are an error as well, also where that is in a folder.
- **It has limits:** 10,000 files, 16 MiB a file and 64 MiB in all. A fetch stops after 5 minutes or 256 MiB.
- **The content hash** is the SHA-256 of a text. Its first line is `wave content 1`. Each file has one more, with the SHA-256 of its bytes, their number and its path from the folder of the package with `/` between the parts: `2c8b08da… 4 a/c.wave`. One space stands between them, `\n` ends every line, hashes are in small hexadecimal digits, and the lines are in the order of the bytes of their paths. Every file of the commit counts, with the bytes that git has. That a file can be run does not count, and `wave` writes none that can be. Nor does an empty folder, which git does not have either.
- **A tag that moved is an error** and no update: the content is not what `wave.lock` names. The first fetch believes what the address gives, as nobody has seen that content before.

### Where things live

Everything that is fetched or can be made again is in one folder per user. A project holds its source and what it built.

| What | Where |
|---|---|
| The folder | `~/Library/Caches/wave` on macOS, `~/.cache/wave` or `$XDG_CACHE_HOME/wave` on Linux, `%LocalAppData%\wave` on Windows. `WAVE_CACHE` names another |
| Dependencies | `packages/<content hash>/` in it, unpacked once and shared by all projects. The hash is compared again each time `wave` uses one |
| Results of the compiler | `results/<key>` in it: checked bodies, tests that passed, and object files, also shared |
| What was built | `out/<target>/` in the project, which `wave new` tells git to ignore |

- **No copies per project.** Ten projects with the same version of a package have it once. The path has the hash in it and not the name, so two versions never mix.
- **Dependencies are read-only.** To change one, fetch its source yourself and set its `path`. A fetched package is unpacked under another name and moved into place when its hash is right, so a broken download or two builds at once leave nothing half done.
- **The key of a result is everything it depends on:** the input, the settings, the target, the versions of `wave` and Clang, and the system's headers. So a result is never out of date, only unused. Going back to an earlier branch finds the earlier results.
- **The folder can be deleted at any time.** A build then takes longer, and gives the same bytes. Each entry has a checksum. One that does not fit is thrown away and made again.
- **It stays small by itself.** Results that nobody used for 30 days go, and the oldest go first above 5 GB. Both numbers are first guesses. `wave cache` shows what is there, and `wave cache clean` empties it.
- **`wave vendor`** copies the dependencies into `vendor/` in the project, for a build that must work when their servers are gone. If the folder is there, it is used for all of them, and its hashes must fit `wave.lock`.
- **On a build server** the folder is kept between runs. Only results that a trusted branch made should be given to others, since a checksum shows damage and not intent.

### On a build server

`wave ci` is one command for all that has to hold before work is merged. It takes no options, changes no file of the project, and does the same on every machine, so what fails on a server can be tried at home.

| Step | It fails if |
|---|---|
| `lock` | `wave.lock` does not fit `wave.toml`, or a package is not what it names. Its line names the packages whose C is trusted, and an unsafe version that is known of is a warning |
| `layout` | `wave fmt` would change a file |
| `check` | `wave check` finds an error, or an example or a test fails, those in `examples/` too |
| `compiled` | An example or a test fails when it is compiled, with Clang's sanitizers on, or the tests of a program take over five minutes. Tests that call C run only here |
| `build` | The program or the library of the package cannot be built |
| `promise` | There is a `spec.lock`, and the package promises something else than it says. `wave accept` makes that visible in the change |

- **One run tells all.** A step that fails does not keep the others from running, but for those that need it: all but `layout` need the packages that `lock` finds, and the last three need programs that can be compiled. An example or a test that fails does not make that impossible, and one that fails compiled as it did in `check` is not told again. The end is one line for each step. One that did not run names the step that kept it from running, and counts as failed. The exit code is 1 if one failed, and 2 in a folder that is in no package.
- **Little is no mistake.** A package without tests, without a `spec.lock`, or with neither `main.wave` nor a `pub extern fn` passes the steps that have nothing to look at, and the end says so.
- **On GitHub** each finding also stands at its line in the pull request. `wave ci` sees by `GITHUB_ACTIONS` where it is. Names and messages come from the change that is looked at, and GitHub takes some lines of the output as commands. So what is in a finding is escaped, and commands are switched off, with a word that nobody can guess, while anything else is printed. All goes to one stream, since GitHub reads both and would not know which line came first. It shows only the first findings of a step, so errors come before remarks, and the log has all of them.
- **The cache** is the folder that `WAVE_CACHE` names. It can be kept under any key, since a result that does not fit is only unused. One that a stranger's pull request may write must not be given to the protected branch.
- **It needs** `wave`, Clang and git, and the network only for packages that are neither in the cache nor in `vendor/`, and for each other version that somebody in the program asks for, since `lock` works out anew which one is taken. It needs no password or key, and none should be in reach of it: the C of a package gets into the program that runs its tests, and has all the rights of the job there. What is escaped guards the log and not the machine. Nor can the result be guarded from that C: it shares its memory with what runs the tests, and may take the place of a function of the system such as `fork`. Whoever takes a change with C in it has to read the C.
- **A test has passed** if it came to its end. C that calls `exit(0)` in the middle has ended its test and not passed it, also in a program that `wave build --tests` makes. If the whole program ends early, what did not run is told, and not counted.
- **Five minutes** is the limit for the tests of one program, without the time to compile it. Then it is stopped with all that it started, but for a process that has left its group, and the test that was running is named. What a test has started ends in the same way when all tests are through, and when `wave ci` is asked to end. Only `KILL` leaves it behind. Whatever ends `wave ci` early leaves its temporary folder. `check` gives up after 50 million steps, which take seconds, so this is for C, for sanitizers and for slow servers.
- **Not there yet:** an action that installs `wave`, and a workflow that `wave new` writes. Both wait for downloads that are ready to run.

### Upgrading

`wave update png` takes the newest version with the same major number, and `--major` goes further. It changes nothing at first and reports:

```
png 1.4.0 -> 1.5.0
  effects   io.net.connect is new, and above the ceiling
  png.png_err
    weakened      `variant too_large()` is new
  the code of png.decode, png.size changed, and nothing that it promises
  used here: 4 of its 14 public definitions, 1 of them unchanged; 2 others changed
the program does not check with it:
  app.wave:6:16: E0111 this match does not cover `too_large` (in `load`)
Nothing was changed. [what to do next]
```

- The report is the difference between what the two versions promise, see The spec lock, cut down to what this program uses, and the errors of a `check` with the new version. All examples and tests of the program run with it before `wave.lock` changes. What the package brings along is compared in the same way.
- **One that only came along** can be updated by its name as well. It then gets a row of its own under `[deps]`, which asks for the newer version.
- **`--accept` writes it,** with `--allow` and the name of each new effect, and `--trust` and the name of each package that newly answers for C. It does not while the program has errors with the new version. To repair those, write the version into `wave.toml` and run `wave update --accept`.
- **What it only points at** is a change of behaviour that no signature, contract or example mentions. It says that the code changed, of which definitions that the program uses, and this includes everything that they call. It cannot say whether that matters: a change that only tidies up looks the same. For that there are the program's own tests.
- **Tried on the JSON tool.** It was split into a package and the program, and ten changes that break or endanger the program were made to the package, see `tests/packages/updated.rs`. Three stop the checker: a new variant, another name, and a new effect. Three let a test of the program fail: a function that takes less, a limit above what the stack allows, and wrong columns in messages; for two of these the report also names the promise that changed. Of the other four it says only that the code of the function changed: 0 is no longer true, another order of an object's members, a sort that takes the square of the time, and a trap for a result that is no number. So six of ten are named with what is wrong, four only with where, and none is left out. The changes were chosen by the author of the report, so this counts what kinds it sees and not how often they happen.
- **A new effect is the alarm.** A package for pictures that suddenly asks for the network stops here, and stops an unattended update as well.
- Nothing is updated by itself, so a repaired hole does not arrive by itself either. A package withdraws a bad version with `withdrawn = ["1.4.2"]` in a later `wave.toml`. `wave outdated` reads that from the newest version of each dependency.
- **A version that harms** gets its reason as well: `unsafe = { "0.1.0" = "writes outside of memory" }`. `wave outdated` then ends with 1, for a job that runs every night. It keeps what it learned in the user's cache, and `wave ci` says it as a warning. It asks nobody itself and never fails for it: the same commit must not pass today and fail tomorrow.

### Making a package for others

1. `wave new png --lib` makes the folder with a front, an example and a test.
2. `wave check` holds it to its own ceiling, from the first line on. A smaller ceiling is worth something, since every user sees it.
3. `wave publish` takes the commit that is checked out, as others would get it: with no file that is not committed, and with the `path` of a dependency ignored. It checks that with its examples and tests, compares the public specs with those of the last tag that is not higher, and says the lowest version that the change allows. The version in `wave.toml` has to be that one or a higher one, and the author writes it there:

| Compared with the last version | Next version | Before 1.0 |
|---|---|---|
| Something is `weakened`, or a public effect is new | Major | Minor |
| Only `strengthened`, or something new | Minor | Patch |
| No public spec changed | Patch | Patch |

An `unknown` change is shown, and the author decides: the number that a `weakened` one would need, or `wave publish --accept` with a lower one. The author may choose a higher number, never a lower one. The command makes a tag in git and does not push it.

- **A package is a git address.** There is no registry, so nobody can occupy a name, and nobody can look one up either. A registry can come later as an index of addresses and hashes. Nothing in a program would change.
- **A package has no way to run code** on the machine that adds, checks or builds it. There is no install script, no macro and no plugin of the compiler.

### Frameworks

A framework is a package that calls the program. It has three ways to do that, and all of them are in its signatures: a function it is given, an `interface` that the program implements, and a `dyn` for things of many kinds.

- **The program keeps `main`.** It calls the framework and hands over its state. Nothing registers itself, since importing runs no code and there are no global variables.
- **Effects stay with whoever causes them.** A framework says `needs { f }` for the function it is given. If the program's function reads files, this shows in the program and does not widen the ceiling of the framework.
- **No annotations and no reflection.** A router is a value that the program builds, and a `match` on the path is often enough.
- **To begin with one,** `wave new shop --from web` copies one of the framework's `examples/`. It is ordinary code from then on, with no tie to the framework but the dependency.

### Libraries for other languages

`wave build --lib` makes one library and one header, and whatever can call C can use them. The prototype in `experiments/export` was called from C, C++, Rust, Swift, Go, Python and Bun. A call from Bun cost about 21 ns there, on a busy machine, so a library for it should do much in one call.

To make this comfortable, `wave build --lib --for bun` is planned to write a folder that `bun add` accepts: the library for each platform, and a TypeScript file with the types, the errors as exceptions, and objects that are freed. It is written from the same facts as the header. Other languages follow if someone needs them.

### C in a package

A package brings in a C library in one of three ways:

| Way | Settings | Use when |
|---|---|---|
| Source, the default | `sources` | The C code can be included. The same Clang builds it, so calls can be inlined and other platforms work |
| Prebuilt, not built yet | One file and content hash per target | Only a binary is available |
| System | `system = true` | The operating system must supply it. The build then depends on that machine, and reports say so |

- **What `[c]` says.** `library` and `headers` have to be there, and either `sources` or `system = true`. With both, the files are linked with a library of the system, which is how a small C file stands between a program and SQLite. `frameworks = ["Cocoa"]` beside either names what the C is linked with on macOS, and means nothing on Linux. A name has only letters, digits and `_`, so none can be an option for the linker. Several packages may name the same one. The file of settings is that of the package, or without one that in the folder of the root. A dependency brings its own. Nothing in it is passed over: what `wave` does not know is `E0810`.
- **Paths** start at the folder of `wave.toml` and stay below it, links included, and so does what a C file includes. One `*` may stand in the name of a file in `sources`. A header is looked for in the folder. If it is not there and `system = true`, it is the system's. C finds its own headers from there too, `"lib/a.h"` and `<lib/a.h>`, before those of the system. So a package is built with its own headers also where the system has another version of the same library. In return none may take the place of a header that the system itself reads: a `string.h` in the folder is refused (`E0810`), and so is a header in a folder called `sys`, `linux`, `mach`, `asm` or the like, in capitals too, since macOS does not tell these apart.
- **Assembly** stands in `sources` too, in files that end in `.S`. They go through the preprocessor with the same headers as C, for the processor and the system that the program is built for. There is no way to list a file for one of them only: it guards itself, with `#if defined(__aarch64__)` around all of it, and is empty elsewhere. All that holds for a C file holds for one of assembly, and its functions need a header like any others. `.s`, which no preprocessor reads, is not taken. On Linux a file that says nothing of the stack does not make it one that code can run on.
- **No options for Clang.** A library that wants a `-D` gets a small C file or header that defines it. `system = true` finds only what Clang finds by itself: no `pkg-config` is asked, and no folder of frameworks can be named.
- A `[c]` section needs `ffi` in the package's ceiling.
- **A package may answer for its C.** With `vouches = true` under `[c]`, `ffi` ends at its public functions: they do not say it, and nobody who calls them has to. Its `extern "c"` functions and its private functions still do. It answers only for C of its own: where it gets to that of another package, which does not vouch, it has to say `ffi` (`E0502`).
  - **The program has to trust it,** with `trust = ["brotli"]` under `[package]` of the root, also if another package brings it along. Packages in between say nothing, and what they say does not count. Without it there is one error, at the root's `wave.toml` (`E0550`), and to trust a package that answers for nothing is one too (`E0810`). Trust lifts `ffi` from the ceilings on the way, and no other effect. It is a claim of a person like an effect that is allowed: nothing checks the C.
  - **Nothing is lost from sight.** The compiler knows for each function whether it gets to such C, and by which calls. `facts` shows it as the effect `ffi`, with the path and with who answers for it. `spec.lock` has it as "C, for which the package answers". `wave.lock` and `wave ci` name the packages.
  - **A function as a value says it.** `fnptr` and closures that get to C have `ffi` in their type, so they do not go where a type allows only `alloc`. They do go where it is open, to `needs { f }`, and there count for the caller like a direct call. An `impl` of an interface whose method does not say `ffi` may not get to C either (`E0503`), since who calls it by the interface, or as a `dyn`, would not learn of it. That is refused at the `impl`.
  - **An example that gets to C** is run as a test that calls C is: `check` counts it, and `wave ci` runs it. A constant or a clause that gets there is refused (`E0502`), and such a function is not effect-free: nothing keeps its results, and `--fuzz` leaves it out.
  - **`threads = true`** says that different objects of the library may be used on different threads at once. Then the body of a `par for` may call it, but not with an object from outside the loop (`E0710`), which all items would share. Without it, that is `E0712`, with the path. A function that calls its `f` inside a `par for` has to say in the type of `f` what is allowed there, so one that gets to C is refused where it is given, with the path.
  - **`shared = ["name", …]`** names externs that wait and only read the C objects that they are lent, so that several calls may have the same one. Like `threads`, it needs `vouches = true`.
  - **`abandon = true` is not built yet,** and refused by name (`E0001`). It is to say that between two calls the library holds no lock and has nothing shared half changed, and that what is never freed is only memory. An isolate could then use it. The package `tls` does not need it: its sessions stay outside, with whoever has the connection. Two things have to be said first. C takes its memory outside of the isolate, so the limit does not count it and a trap does not give it back, unless the C takes our allocator, which Brotli can. And no time limit stops C in the middle, so it ends only after the call. A crash inside C ends the process in any case.
  - **A patch of the C** is then a patch of the package: as long as `spec.lock` stays the same, its version is one, and the program takes it with `wave update brotli --accept`.
- **Sources that would run code before `main`** are refused, and so are those that tell the linker what to do, as `#pragma comment(lib, "z")` does on Linux and `.linker_option` on macOS: a library or a framework that is needed stands in `wave.toml`, where people see it. `wave build` looks for both in the objects that Clang made, so it does not matter how the source asks for it. A library of the system is not looked at.
- `library` names the C library. Two packages in one program may not supply the same one, because C has a single space of names. Nor may the C files of two packages have a function of the same name. Two may use the same library of the system.
- Two packages that declare the same function of C have to say the same of it (`E0813`), as two files of one do. Where they differ, one of them has to change.
- Wave packages are always built from source and linked into one file.
- A module may have one file per platform, such as `clock.linux` and `clock.macos`. All must have the same signatures, and `check` reads all of them on any machine. Their public functions must need some effect other than `alloc`, because an effect-free function has to give the same answer everywhere.
- Building for macOS needs Apple's SDK, which `wave` cannot ship.

`packages/brotli` is the first package here around C: Brotli of Google from its sources, with a small C file in between, and the shape of `deflate`. It answers for its C, and says that it may run on several threads. Nothing public shows the C, not even by an effect, and `spec.lock` holds it to that, so a patch changes no program. It is no part of the library, so only a program that asks for it carries it.

### `wave cc`

`wave cc` runs the bundled Clang with the options of an ordinary C compiler, so an existing C project can use it by setting `CC="wave cc"`.

```
wave cc --target linux-arm64 main.c -o app
```

- It ships the C library headers, startup files and linker for each target it supports. Linux and Windows builds therefore work from any machine. macOS builds need Apple's SDK.
- `wave build` calls the same Clang as a separate program, not as a library, so a crash in Clang is reported as an error and its version can change without touching the compiler.
- Object files from `wave cc` and `wave build` can be optimised together, which allows inlining between C and Wave.
- A project that runs `configure` runs it itself. A Wave package must include the generated settings for each target instead, because `wave build` runs no scripts.
- C++ waits until C works on every target. It needs its own library and headers.

### What Go teaches

| Go does | Here |
|---|---|
| Fetching or building a package [never runs its code](https://go.dev/blog/supply-chain) | Same for Wave code. C is compiled with Clang confined to the package's own files, and not run during the build |
| Picks the [minimum versions](https://go.dev/ref/mod) that satisfy everyone, and checks hashes against a public log | Same versions rule. The log waits for a registry |
| An unused import is an error, imports have no cycles, and a compiler reads only the direct import's summary. Go's authors call the last one [the biggest reason](https://go.dev/talks/2012/splash.article) it compiles faster than C++ | Same. The summary holds signatures and specs. `check` offers the fix for an unused import |
| The project names its toolchain version, and [builds can be reproduced exactly](https://go.dev/blog/rebuild) | Same, including the Clang version |
| A recorded profile guides the optimiser, for [2 to 14%](https://go.dev/doc/pgo) | `wave build --profile`, using Clang's own support |
| Has its own backend, which compiles quickly | Not copied for release builds: Clang gives faster programs and takes longer. For development builds it is open |
| Calls C through cgo, which costs 24 ns a call here and is [off by default when cross-compiling](https://pkg.go.dev/cmd/cgo) | Not copied. Direct calls, and one Clang for every target |

### Compile-time evaluation

A constant may call any function that needs nothing. There is no `comptime` keyword and no second language: the same function also runs at run time.

```lang
fn make_crc_table() -> array[u32, 256]
    ensures result[1] == 0x77073096
{
    var table = array.filled[u32, 256](0)
    for i in 0..256 {
        var c = u32(i)
        for step in 0..8 {
            c = if c & 1 == 1 { 0xEDB88320 ^ (c >> 1) } else { c >> 1 }
        }
        table[i] = c
    }
    table
}

const crc_table: array[u32, 256] = make_crc_table()
```

- The interpreter runs the call during `check`, with limits on steps, stack, memory and result size. The value is stored in the program, so nothing runs before `main`.
- A trap, a broken contract, an unhandled failure or a reached limit is a compile error at the constant, whether or not anything uses it.
- The result may hold no heap memory, reference, `fn`, linear value or shared type. A constant may be a `str`, since its text lies in the program. A `fnptr` may be in it, since it holds nothing but which function it is, so a table of commands or routes can be a constant.
- In the type of a constant, and nowhere else, a `str` may be what an `array`, an `option` or a generic struct is of, at any depth: `const keywords: array[str, 58] = [...]`, `array[pair[str], 4]`. A field that is declared `str` stays refused. In such a table every text is written as a literal, or names a constant whose texts are (`E0201`): a literal lives as long as the program, and what a call gives need not.
- A table of texts is a reference like any other: it is read, indexed, looped over, matched and counted with `len`, and never stored, returned, copied or given to a generic function. Nothing changes one, also not through a name for a part of it (`E0201`). What is read out of it lives as long as the program, so it may leave a function whatever its `from` says. Every other reference in a constant is refused.
- A constant may use other constants, but not in a cycle.
- The code cannot ask which target it is built for, so a constant has the same value everywhere. No code reads a file while it runs at compile time: a constant may hold one of its package, see below.

#### Files in constants

A compiler carries its library, and a server its pages. Such a file is the value of a constant:

```lang
import embed

const page: str = embed.text("pages/index.html")
const logo: slice[u8] = embed.bytes("pages/logo.png")
```

- `embed.text` gives the file as a `str`, and it has to be UTF-8. `embed.bytes` gives it as a `slice[u8]`, whatever it holds. Either is taken byte for byte, with the line ends that it has.
- Each stands only as the whole value of a `const`, and the path is written there as a text (`E0904`). So the files that a program holds are known by looking, and no function reads one. A table of files names their constants: `const pages: array[str, 2] = [index, about]`.
- What it gives is a reference like a table of texts: it lies in the program, is never copied or changed, lives as long as the program, and may leave a function whatever its `from` says. `copy` makes a `string` or a `vec[u8]` of your own. A second constant may name a `str` of this kind, and no other may name a `slice[u8]`: it is no value that a constant could keep (`E0201`). Other constants compute from it as from any constant.
- The path starts in the folder of the package, or of the file that `wave` was given where there is no `wave.toml`, as that of an import does. A dependency finds its files in its own package. The path has `/` between its parts, on Windows too, none of them empty, `.` or `..`, in printable ASCII that every system takes for a name. No link may lead out of the folder, and the file has exactly the spelling that the path has (`E0905`). A folder, a pipe, a device or a socket is refused without being opened.
- A file has at most 16 MiB (`E0905`), which is what a package can hold for one file, so what a program may hold it may publish. A package holds 64 MiB in all.
- The file is part of the package: it counts for its content hash, and `wave publish` checks the commit, so one that is not committed is missing there. It is read each time the program is checked or built, so a changed file is seen at once, and the key of the object that holds it has its bytes. In `spec.lock` a public constant that holds or reaches a file has a hash of the file.
- In the C it is a text of C, in one place for the whole program, so the C that `-o X.c` writes needs no file beside it. Clang 22 compiles that C in 0.1 to 0.3 s for a file of 1 to 10 MiB in a program that reads it through, and where it sees through the whole array it can take 6 s for 10 MiB of random bytes. A list of numbers takes 15 s for 1 MiB and 60 s for 10. `#embed` is as fast, and needs the file beside the C.

This is the part of Zig's `comptime` that keeps signatures honest. The rest is left out:

| Zig uses `comptime` for | Here |
|---|---|
| Constants and tables | Constant calls |
| Generics | Type parameters, checked once against their bounds |
| Code generated from a type's fields | `derives`, for a fixed list of interfaces |
| Types computed by code, `anytype` | Not in the language. A body would have to be checked again for each use, and a signature would no longer say what it accepts |
| Conditional compilation | Not through constants |

## Grammar

The parser is recursive descent with two tokens of lookahead and no backtracking. A newline ends a statement unless it is inside `( )` or `[ ]`, the line ends in an operator, comma or `=`, or the next line starts with a clause word, a dot, `and`, `or`, `catch` or `else`. In a signature the opening brace may start a line. Clause words are `fails`, `needs`, `requires`, `ensures`, `changes`, `audit`, `example`, `traps`, `derives` and `invariant`. Every comma-separated list inside brackets may end in a comma.

```ebnf
file     = { import | [ "pub" ] item }
import   = "import" name { "." name }
item     = type_def | const_def | iface | impl | fn_def | extern | test
type_def = "type" name [ generics ] "=" [ "copy" | "linear" [ "extern" ] | "extern" ] ( struct | enum | "id" )
           [ "derives" name { "," name } ] { "invariant" expr }
struct   = "struct" "{" [ field { "," field } ] "}"
field    = [ "pub" ] name ":" type
enum     = "enum" "{" variant { "," variant } "}"
variant  = name [ "(" type { "," type } ")" ]
const_def= "const" name ":" type "=" expr
iface    = "interface" name "{" { head } "}"
impl     = "impl" [ generics ] path "for" type "{" { method } "}"
generics = "[" name [ ":" bound ] { "," name [ ":" bound ] } "]"
bound    = ( path | "any" ) { "+" ( path | "any" ) }
extern   = "extern" string head { clause }
test     = "test" string block

fn_def   = [ "access" | "iter" | "interrupt" | "extern" ] head { clause } [ "else" expr ] block
                                              (* else: only after extern *)
method   = head { clause } block
head     = "fn" name [ generics ] "(" [ param { "," param } ] ")" [ "->" ret ]
           [ "fails" fail { "|" fail } ] [ needs ]
param    = name ":" [ "mut" | "move" ] type
ret      = [ "mut" ] type [ "?" ] [ "from" lender { "," lender } ]
lender   = path | "const"
fail     = path
needs    = "needs" "{" [ effect { "," effect } ] "}"
effect   = [ "await" ] path | "par"
clause   = [ "audit" ] ( "requires" | "ensures" ) expr | "example" expr | "traps" expr
         | "changes" path { "," path }
type     = ( path | "box" ) [ "[" ( type | int ) { "," ( type | int ) } "]" ]
         | ( "fnptr" | [ "mut" | "move" ] "fn" ) "(" [ mtype { "," mtype } ] ")"
           [ "->" type ] [ "fails" fail { "|" fail } ] [ needs ]
mtype    = [ "mut" | "move" ] type
path     = name { "." name }

block    = "{" { stmt } "}"                      (* a final expression is the value *)
stmt     = ( "let" | "var" ) ( name [ ":" type ] | path "(" name { "," name } ")" ) "=" expr
         | "_" "=" expr
         | ( "defer" | "errdefer" ) stmt
         | leave | "yield" [ "mut" ] expr | "assert" expr
         | [ [ "await" ] "par" ] "for" bind { "," bind } "in" expr block
         | "for" "await" name "in" expr block    (* what a channel receives *)
         | "while" expr block
         | "mut" expr                            (* a returned mut reference *)
         | expr [ assign_op expr ]
leave    = "return" [ expr ] | "break" | "continue" | "fail" expr
bind     = [ "mut" ] name
assign_op= "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "+%=" | "-%=" | "*%="
         | "|=" | "&=" | "^=" | "<<=" | ">>="

expr     = or [ "catch" name block | "else" block ]  (* a clause has neither outside brackets *)
or       = and { "or" and }
and      = not { "and" not }
not      = "not" not | cmp
cmp      = range [ ( "==" | "!=" ) range
                 | ( "<" | "<=" ) range [ ( "<" | "<=" ) range ]
                 | ( ">" | ">=" ) range [ ( ">" | ">=" ) range ] ]
range    = sum [ ".." sum ]
sum      = term { ( "+" | "-" | "+%" | "-%" | "|" | "^" ) term }
term     = unary { ( "*" | "/" | "%" | "*%" | "&" | "<<" | ">>" ) unary }
unary    = ( "-" | "~" | "try" | "await" | "box" | "copy" | "move" | "catch" ) unary | postfix
postfix  = primary { "." name | "[" item_arg { "," item_arg } "]" | "(" [ arg { "," arg } ] ")" }
item_arg = expr | type                       (* a type if it starts with fn, fnptr or box[ *)
         | ".." sum | sum ".."                (* a range with an end left out, only to slice *)
arg      = [ name ":" ] [ "mut" ] expr
primary  = literal | name | "?" | "(" expr ")" | block
         | "if" [ "mut" ] expr [ "is" pattern ] block [ "else" ( block | if ) ]  (* mut only with is *)
         | "with" [ bind { "," bind } "=" ] expr block [ "else" block ]
         | "match" [ "mut" | "move" ] expr "{" { pattern { "|" pattern } "=>" ( leave | expr ) "," } "}"
         | "fn" [ "[" capture { "," capture } "]" ] [ "(" [ param { "," param } ] ")" ] block
         | "nursery" [ "[" int "]" ] name [ "within" expr ] block
         | ( "all" | "any" ) name "in" range ":" expr
         | "[" [ expr { "," expr } ] "]"
capture  = [ "mut" | "move" ] name
pattern  = "_" | literal | path [ "(" pattern { "," pattern } ")" ]
```

A `string` is a text in quotes or a raw text, and `literal` includes both.

A name has the letters `a` to `z` in both sizes, digits and `_`, and does not begin with a digit. Two names that look the same are therefore the same. Texts and comments hold any character except those that nobody sees (`E0002`, and `E0810` in a `wave.toml`). People review what agents write, and agents read these files: tag characters can hide instructions from the person who reviews them, and others show the rest of a line in another order than the compiler reads it.

| Refused | What it does |
|---|---|
| U+061C, U+200E, U+200F, U+202A to U+202E, U+2066 to U+206F | Turns or changes the order in which text is shown |
| U+00AD, U+180E, U+200B, U+2060 to U+2064, U+FEFF, U+FFF9 to U+FFFB | Makes two texts differ that look the same |
| U+E0000 to U+E007F, the tag characters, and U+E0100 to U+E01EF | Holds text that nobody sees |

U+200C, U+200D and U+FE00 to U+FE0F are allowed, since Persian, the scripts of India and emoji need them. A text that needs a refused one says `\u{202E}`, and a comment names its number. What `wave` itself prints shows such a character as its number.

Blocks, brackets, operators, types and patterns nest at most 1,000 levels deep, counted together. A chain such as `a + b + c` has a level for each operator.

`break` and `continue` do not stand in the condition of a `while`, where one reader would take them for that loop and another for the one around it (`E0121`). A closure or a loop in there has its own.

### Raw text

`r#"` begins a raw text, and the first `"#` behind it ends it. Text that is full of quotes and braces, such as JSON, needs no escapes this way: `r#"{"a": [1, {}]}"#`.

- **Nothing inside is special.** A backslash and a brace are characters like any other, so a raw text has no escapes and cannot hold values. Every character stays as it stands in the file, line breaks and carriage returns included, and `fmt` changes none of them. A raw text may go on over several lines.
- **It is a text like any other.** It has the type and the behaviour of a text in quotes that holds no values, and stands wherever one may: in a constant, a pattern, a contract, the name of a test, or as a value between the braces of another text.
- **More `#` for text that holds `"#`.** There may be any number of them, and as many stand behind the text as in front: `r##"…"##`.
- **At least one `#`.** `r"…"` is an error, so that there is one way to write a raw text. `check` offers to add both `#`, unless it cannot tell where the text was meant to end.
- **A raw text that is never closed is an error where it begins.**

```lang
const query: str = r#"{"name": "Ann", "tags": [{}]}"#

const usage: str = r##"usage: raw FILE
  FILE holds texts such as r#"{"a": 1}"#
"##
```

### Names and types

`v[i]` and `map.new[string, u32]` share one syntax tree node. Name resolution decides whether the brackets hold indexes or types, never the parser.

### Names the library fixes

`context` and `check` supply these on demand. They are listed so that a first draft guesses fewer names. Their signatures are still a draft. `main` may return a `u8`, which is the program's exit code.

| Module | Functions |
|---|---|
| `core` | `min`, `max`, `abs`, `checked_add`, `checked_sub`, `checked_mul`, `replace`, `swap_places`, `dbg`, `ms`, `sec`, `mb`. They need no import, and nothing stands in front of them |
| `option`, `result` | `some`, `none`, `ok`, `err`, `is_some`, `unwrap_or` |
| `vec`, `slice` | `new`, `with_room`, `len`, `push`, `pop`, `append` (copies a slice behind what a `vec` holds), `append_moved` (puts a whole `vec` there and copies nothing that its elements own), `insert_at`, `remove_at`, `sort_by`, `swap` (equal indexes do nothing), `sort`, `split`, `chunks`, `pair`, `lift` with `lifted` and `pull` in its block, `clear`, `drain`, `sum`, `dot`, `count`; `vec.from_buf` takes over the room of a `buf`; `join` puts a list of `string` together with a text between them. `same_bytes(a, b)` compares two `slice[u8]`, for secrets. In a compiled program its time depends on their lengths alone. The interpreter does not promise that. `find_bytes(v, what)` gives where one `slice[u8]` starts in another for the first time, as an `option` |
| `map` | `new`, `insert`, `lookup`, `entry`, `remove`, `contains`, `len` |
| `store`, `pool` | `new`, `add`, `drain`, `len`; for `pool` also `remove`, `is_live`, `pair` |
| `str`, `string`, `items` | `len`, `bytes`, `trim`, `find`, `contains`, `starts_with`, `ends_with`, `append`, `parse_i64`, `parse_f64`; `string.from_code` makes a character from its number, `string.from_bytes` checks UTF-8, `string.view` does so and copies nothing, and `string.from_c` copies text from C. `find`, the two that parse and the three that make a `string` give an `option`. `words`, `lines` and `split` give pieces to loop over, and `collect` copies them into a `vec[string]`. `split` keeps empty pieces and traps on an empty separator. `replace_all`, `repeat`, `ascii_upper` and `ascii_lower` make new text; the last two change only the 26 letters of ASCII |
| `blob` | `new`, `bytes`, `len` |
| `array` | `filled`, `from_fn`, `drain`, `len`. `from_fn(f)` asks `f(i)` for each element, from 0 on, so nothing is copied. If `f` fails, that ends it: what was made before is dropped, and nothing else. So the elements are none that must be used up |
| `term` | `print`, `print_error`, `read_line`, and `read`, see Standard input below; `write` gives out bytes as they are, with no line end, and says whether anybody may still read them. It is false once the other end of a pipe was closed, which may show only at a later call. `print` does not notice that, and what it prints is lost. If it is lost for another reason, such as a full disk, the program says so on standard error once `main` has ended, and its exit code is 1 unless `main` gave one that is not 0 |
| `simd` | `load`, `splat`, `equal`, `either`, `first`, see Vector code |
| `math` | `sqrt`, `sin`, `cos`, `pow`, `floor`, `round`; `bits` and `from_bits` for an `f64` as its bits and back, `bits32` and `from_bits32` for an `f32`. NaN has one pattern there, since chips and Clang leave different ones |
| `ordered` | Two types with another order than what they hold, see Other orders below: `down` and `float` |
| `buf` | `new`, `from_vec`, `push`, `pop`, `swap`, `pair`, `drain`, `cap`, `len`. A table with holes is a `buf[option[t]]` filled and emptied with `replace` |
| `ringbuf` | `new`, `push_back`, `push_front`, `pop_back`, `pop_front`, `drain`, `cap`, `len`, and `r[i]` for the one that has `i` before it. It never grows and no element moves; `deque` is the one that grows. What it holds need not lie side by side, so there is no slice of it |
| `fs` | `open`, `create_temp`, `open_append`, `read`, `read_at`, `read_all`, `write`, `persist`, `discard`, `close`; `facts`, `facts_behind`, `real_path`, `make_directory`, `remove`, `remove_directory` and `rename`, see What a path leads to below; `list` gives a directory as a `vec[fs.dir_entry]`, sorted by name. Each has a `name` and a `kind`: `regular`, `directory`, `symlink` or `special`. A link is named and not followed. `open_under` opens a file below a folder, see Files below a folder. `read`, `read_at` and `read_all`: see Reading a file below. `size` gives the bytes of a file without reading it, and follows a link. `name_bytes` gives the bytes of a path, see Names that are not text. `fs_err` is `not_found`, `denied`, `exists`, `not_a_directory`, `is_a_directory`, `not_empty`, `not_text` or `io_failed` with the system's number |
| `net` | `connect`, `listen`, `port`, `accept`, `read`, `read_all`, `write`, `finish`, `close`, see Connections below. `net_err` is `bad_address`, `unknown_host`, `refused`, `unreachable`, `disconnected`, `in_use`, `denied`, `exhausted`, `not_text`, `too_much` or `io_failed` with the system's number. It is `exhausted` when the system has no room for one more connection. The listener still works, so a server can wait and accept again |
| `atomic` | `new`, `load`, `store`, `swap`, `add`, `max`, `bit_or`, `bit_and`, `cas`, see Atomics |
| `signal` | `new`, `notify`, `wait` |
| `channel` | `new`, `send`, `offer`, `reserve`, `put`, `recv`, `poll`, `drain` |
| `hook` | `new`, `id`, `state`, `close` |
| `mutex` | `new`; `with mut g = lock(m) { }` is a form of the language |
| `isolate` | `run` and `outside`, and `mb`, which needs no import, see Isolates. `isolate.ended` is `trapped`, `too_much`, `too_late` or `no_place` |
| `clock` | `now`, `left`, `wall`, `sleep`, `ms`, `sec`, and for a `test` also `pretend`. `now` is for how long something takes, and `wall` for when it was. `now` gives the nanoseconds since a moment that stays the same while the program runs, as an `i64`, so that two of them can be subtracted. It never goes back, and it is no date. `left(d, since)` is what is left of the duration `d` that began when `now` gave `since`, and nothing once it is over, for one limit on several steps: `within clock.left(d, since)`. In a `test` that moment is its start. `wall` gives the date, see The date below |
| `rand` | `repeatable`, `range`, `fraction`, `shuffle`, `secret_range`, `secret_bytes`, see Random numbers below |
| `embed` | `text` and `bytes`: a file of the package as the value of a constant, see Files in constants |
| `env` | `get`, and for a `test` also `pretend`, see The environment below. `env_err` is `not_text` |
| `proc` | `command`, `run`, `start`, `read`, `wait`, `stop`, and for a `test` also `pretend`, see Other programs below; `asked`, and for a `test` `pretend_asked`, see Being asked to end. `proc_err` is `not_found`, `denied`, `no_directory`, `bad_text`, `exhausted`, `too_much` or `io_failed` with the system's number |

**Types of a module.** This holds for the library and for the files of a program. A type of the library is written with its module, such as `fs.file`, `net.conn` or `clock.duration`, so a program may have a type `file` of its own. Three kinds have nothing in front: a type with the name of its module, such as `channel` or `map`; one called like its module with `_err` behind it, such as `fs_err`; and what belongs to the language, which includes `handle` and `timed_out`. Where the module is forgotten and one type of that name is there, `check --fix` adds it. In `a.b(…)` with a module `a`, `b` is the function of that name if there is one, and otherwise the constructor of the type. So `rand.repeatable(7)` calls the function, and there is no other way to make one. A variant may be written with the whole name of its type, also in a pattern: `proc.ending.exited(0)`. For `proc.exited(0)`, without the type, `check` says how to write it. The short `exited(0)` is enough where the type is known from elsewhere, as in `f.ending == exited(0)`. Where nothing tells the type, a short name is only ever one of the program's own. A variable called `proc` hides the module.

**Other orders.** `sort`, `heap`, `lists` and `<` go by the order of the type, which only `derives order` gives. For another order there is another type, so a list that is in order for one function is in order for all:

```lang
import ordered

type offer = struct { stars: ordered.down[i64], price: ordered.float, name: string } derives eq, order

fn best_first(offers: mut vec[offer]) needs { alloc } {
    push(mut offers, offer(stars: ordered.down(value: 4), price: ordered.float(value: 9.5), name: "tea"))
    sort(mut offers)     // most stars first, among those the cheapest, among those by name
}
```

- `ordered.down[t]` turns the order of any `t` round. `eq`, `hash` and `show` are those of `t`.
- `ordered.float` gives every `f64` a place: `-0.0` before `0.0`, and NaN after every number, whatever its sign, as `min` and `max` have it. Its `==` agrees with that, so NaN equals NaN and `-0.0` is not `0.0`, and it can be a key of a `map`.
- Both hold one public field, `value`, and take no more room than it. `sort` is as fast on a `down[i64]` as on an `i64`. For an order that is needed in one place only, there is `sort_by`.

**Random numbers.** `rand` has two kinds, and only what is called `secret_` is fit for keys, passwords, tokens and codes.

- `rand.repeatable(seed)` gives a generator, a plain value of the type `rand.repeatable`. It needs no effect, and the same seed gives the same numbers on every system and in every version. Whoever sees a few of them can work out all others. It is not copied without a `copy`, since the copy gives the same numbers again.
- `range(mut r, from, to)` gives an `i64` that is at least `from` and less than `to`, each as likely as the others. It traps when there is none. `fraction(mut r)` gives an `f64` that is at least 0 and less than 1. `shuffle(mut r, mut v)` puts a list in any order, each as likely as the generator can make it.
- `rand.secret_range(from, to)` and `rand.secret_bytes(n)` come from the system's own generator and need `io.rand`. They trap if it has none. A seed that nobody chose is `rand.repeatable(rand.secret_range(0, 1 << 62))`.
- In a `test` and under `--seed` secret numbers come from a generator of their own, a `rand.repeatable` with that seed, 0 in a `test` without one. Asking for them does not change whose turn it is.

The numbers of a `rand.repeatable` are fixed. It is xoshiro256** 1.0, whose state is the first four numbers of SplitMix64 from the seed, as [its authors](https://prng.di.unimi.it) advise. `range` multiplies the next number with how many there are to choose from and takes the upper 64 bits of the 128, plus `from`. A number whose lower 64 bits are less than 2^64 modulo that count is thrown away, and the next one is taken ([Lemire, 2019](https://arxiv.org/abs/1805.10941)). `fraction` is the upper 53 bits of the next number, divided by 2^53. `shuffle` goes from the last element to the second, and swaps each with one out of `range(0, i + 1)`, where `i` is its index.

**The environment.** `env.get(name)` gives the value of a variable as an `option[string]`, and needs `io.env`. The arguments of the program come to `main`.

- That there is no such variable is no failure, and gives `none`. So does a name that no variable can have: an empty one, or one with a `=` or a zero byte. A value that is not UTF-8 is `not_text`.
- Nothing changes the environment of the program itself. C gives no safe way to do that while there are other threads.
- A `test` begins without any variable, and its block says what there is: `env.pretend("PORT", "9000")`. Only that block can call it (`E0616`), and nothing that it calls. It traps for a variable that no system could have. Under `wave run --seed` the variables are the real ones, as the arguments are.

**Standard input.** `term.read_line()` gives the next line without its end, and `none` when there is no more. `term.read(most)` gives bytes as they come: it waits until there is something, and gives that, up to `most` bytes. None at all says that the input has ended. `most` below 1 traps.

- Both take from what was read ahead, so they can take turns and lose nothing of each other. C that reads standard input by itself misses what is there.
- `read` is awaited, and in a compiled program other tasks go on meanwhile. `read_line` stops its thread, and with it all tasks there.
- What waits for a terminal cannot be cut short: while nobody types, no `within` and no cancelling ends a `read`, and the nursery around it waits for a key.
- In a `test` the input is empty.

**The date.** `clock.wall()` gives a `clock.moment`: the whole `seconds` since 1970 began in UTC, and the `nanos` within the second.

- `nanos` is from 0 to 999,999,999 and counts forwards, also before 1970, where `seconds` is negative. So moments compare as they should, and two equal ones are one time.
- It is what the computer believes. Somebody may set it, and it may jump, also back. So it never tells how long something took: that is for `now`, which never goes back and is a plain `i64`, so nobody takes one for the other. Which day that is tells `dates`.
- A `test` begins at 0, and the date goes on with its simulated time. `clock.pretend(m)` says another one, and only the block of a `test` can call it (`E0616`). It traps for `nanos` outside of their range, and for `seconds` further from 1970 than 2^62. The time of `now`, and whatever sleeps, notices nothing.
- Under `wave run --seed` it begins at 0 as well.

**Reading a file.** What `open` gives stands at the first byte, and each read goes on where the last one ended.

- `read(mut f, most)` gives the next bytes as a `vec[u8]`, whatever they are. There are `most` of them unless the file ends before, and none once it has ended. So the pieces are the same on every system. Asking for less than one byte traps.
- `read_at(f, from, most)` gives the bytes from the place `from` on, `most` of them or fewer where the file ends. It moves nothing: `read` goes on where it was, so several tasks may read one file in several places at the same time. Asking for less than one byte traps, and so does a place before the first one. What has no places, such as a pipe, is `io_failed(29)`.
- `read_all(mut f)` gives all that is left as a `string`, and is `not_text` if that is no UTF-8.
- A file is read as it is asked for, and not kept in memory. Whoever changes it meanwhile may be seen. `open` reads the first 64 KB ahead, so a shorter file is not open in the system any more when `open` has ended. In a program that calls `read_at` it stays open until `close`, and `read_at` gives what the file has by then.

**Other programs.** `proc` starts them, as children of this one. That needs `io.proc`, whichever program it is.

```lang
import proc

fn head_of(repository: str) -> string fails proc_err needs { suspend, io.proc, alloc } {
    var c = proc.command("git", ["rev-parse", "HEAD"])
    c.dir = some("{repository}")
    let f = try await proc.run(c)
    if f.ending != exited(0) { return "" }
    unwrap_or(string.from_bytes(copy f.out), "")
}
```

- `proc.command(program, args)` gives a value whose fields can be changed: `dir` is the folder it runs in, `env` is added to our own variables, or to none if `clean`, and `stdin` is what it gets to read. Each of `stdout` and `stderr` is a `pipe` to us, `inherit` for the place where ours go, or `nothing`.
- **No shell** is asked, so nothing in an argument is a `*`, a `$` or a `;`. That does not stop a value that looks like an option: a path from a stranger may begin with `-`. Put `--` before it if the program knows that, or `./`.
- `run` starts it, gives it its input, takes both outputs and waits for the end. `f.ending` is `exited` with its code or `killed_by` with the number of a signal. A program that says it went wrong is no failure of `run`. With more than `most` bytes in both outputs together, 64 MiB unless changed, `run` kills it and fails with `too_much`. A negative `most` traps.
- `start` gives a `proc.child`, which is linear: `wait` or `stop` ends it, so none is forgotten. `read(mut c)` waits for the next piece of an output, `out` or `error`, and gives `none` when the child has ended and all was read. A child that says more than is read has to wait, so `most` means nothing here. `wait` throws away what nobody read. `stop` kills it and waits for its end.
- `read`, `wait` and `run` all give the child its input and empty its pipes, so neither side waits for the other for ever.
- **Cancelling** a `run` or a `wait` kills the child and waits for its end, and only then does the task end. A cancelled `read` loses nothing. A trap also ends all children first. That does not hold when something else kills this program, and it does not hold for what the children started themselves.
- When a child has ended, what it wrote is read, and nobody waits for a program of its own that still has the pipe.
- A name without a `/` is looked for in our own PATH, whatever `env` says. A part of PATH that is empty or does not begin with `/` is passed over, since it would mean the folder one happens to be in. A name with a `/` counts from our own folder and not from `dir`.
- A child gets the three streams and nothing else that this program has open, no signal is blocked, and it takes a broken pipe and the end of its own children as any program does. This needs macOS or glibc 2.34, and `build` says so elsewhere.
- `bad_text` is what no system can pass on: a zero byte, or a variable whose name is empty or has a `=`. Fields can be changed until the start, so nothing is said before.
- One task at a time uses a child. Items of an `await par for` may start their own on any thread, but not share one from outside (`E0710`). A child goes to another thread as a `net.conn` does: moved through a channel, while nobody waits for it.
- `exhausted` says that the system had no room for one more program or for the files it takes: up to seven while it starts and four while it runs, and on Linux one more. The program has not begun, so one can wait and try again. Only on Linux, if another thread takes the last file at that very moment, may it have begun and been killed at once.
- **In a `test`** no program starts. Its block says what one would do: `proc.pretend(c, sec(5), proc.finished(ending: exited(2), out: …, error: …))`. It goes for a command that is equal in every field. The last one said counts, and any other command is `not_found`. The outputs are there at once and the end comes after that time, which passes only while everybody waits. A seed cuts up what `read` gives. Only the block of a `test` calls it (`E0616`).
- `wave run --seed` traps when a program is to be started, since nothing could make that do the same again.

**Writing a file.** `create_temp` begins one that nobody sees, and `persist(move tmp, path)` puts it at its place.

- Whoever opens `path` finds the file that was there before or all of the new one, never a half. When `persist` fails, the old one stays and nothing is left of the new one.
- It is written beside its target, in a file of its own whose name begins with `.wave-`, and then renamed. A program that is killed in the middle leaves that file, and no other program uses it again. It is safe to remove once its program is gone.
- **Who may read it.** While it is written, its owner alone may. Then it gets the rights of the file whose place it takes, so a secret stays one, and where there was none, those that any new file of the program gets. Whoever runs the program with the right to do so also keeps the owner and the group. Otherwise the new file belongs to whoever writes it, and if that changes the owner or the group, the group and all others may do only what both could before. The bits that let a program run as somebody else are not taken over, nor are lists of rights that go beyond owner, group and others.
- **A link** at `path` stays, and the file it leads to is replaced, as when one writes through it, also if that file is not there yet. A new file is made beside that one, so this needs the right to write in its folder.
- This protects from a program that ends, not from a computer that loses its power: `persist` does not wait until the disk has everything.

- `open_append(path)` opens a file to write behind its end, or makes one that is empty. That is a `fs.appended`, and `write` and `close` take it as they take the others. Each `write` goes to the end as it is by then, so programs that write into one log do not write over each other. When one fails, a part of it may be there. Nobody waits for the disk here either.

**What a path leads to.** These look at folders and change them. A failure leaves all as it was.

- `facts(path)` gives a `fs.facts`: its `kind`, as in `list`, its `size` in bytes, and when it was `changed`, as a `clock.moment`. The size is 0 for whatever is no regular file. A link is told as a link, and `facts_behind` tells what it leads to.
- `real_path(path)` gives where a path really leads, as the system says it: from the root, with every link followed and no `.` or `..` left. All of it has to be there, so what leads nowhere is `not_found`, and links that go round are `io_failed` with the system's number. It reads the path and no file, and needs `io.fs.read` and `alloc`. In a `test` there are no links, and the program stands in `/home`. The system may answer otherwise the next moment: it is no permission, and `open_under` is the way to stay below a folder.
- `make_directory(path)` makes one folder. If anything is there, it is `exists`, and `not_found` without the folder around it. `folders.make` makes those as well, see Folders and what is in them.
- `remove(path)` removes a file, or a link and not what it leads to. A folder is `is_a_directory`. `remove_directory(path)` removes an empty folder, and any other is `not_empty`. Nothing here removes what is in a folder.
- `rename(from, to)` does it in one step, so nobody finds neither. A file replaces a file, and a folder an empty folder. Otherwise it is `is_a_directory`, `not_a_directory` or `not_empty`, as for `remove`. To another disk it is `io_failed(18)`: that takes a copy. A folder does not go into itself: `io_failed(22)`.
- Systems disagree about paths that end in `/`, so here one always means a folder and never a link to one: `remove("link/")` is `not_a_directory`. To rename or remove a folder by a path that ends in `.` or `..` is `io_failed(22)`. One difference is left: a folder that is to replace a file inside of itself is `not_a_directory` on macOS and `io_failed(22)` on Linux and in a `test`.

**Files below a folder.** `fs.open_under(root, name)` opens a file below `root` and never leaves it, whatever `name` says and whoever changes the folder meanwhile.

- A `name` that is empty or absolute, or that has an empty part, a `.` or a `..`, or that is no name at all, see below, is `denied` before anything is looked at. So `a//b` and `a/` are.
- Each part is opened inside the folder that is open already, and no link in `name` is followed: a link is `denied`. A folder that is swapped for a link during the walk gains nothing. Links in `root` itself are followed, since the caller chose it.
- Only a regular file is opened. A folder, a pipe, a socket and a device are `denied`, and opening one never waits.
- Every folder on the way must be readable, not only searchable.
- A file outside that has a second name below `root`, by a hard link or a mount, cannot be told from any other.

**Files in a `test`** are in memory, and refused where a system refuses them, with the same error.

- There are three folders: `/`, `/tmp` and `/home`, where the test stands, so a path without a `/` in front begins there. Any other folder has to be made first: `fs.make_directory("a")`, and then `fs.make_directory("a/b")`. Writing `a/b/c` without them is `not_found`.
- Who has a file open reads on in it, whatever its path leads to meanwhile, and finds what was put behind its end.
- Not simulated: links, permissions and a full disk. No test sees one of these, so a program that depends on them has to be tried on real files.
- Under `wave run --seed` the files are the real ones.

**Names that are not text.** To the system a name is bytes, and to a program it is a `str`. `list` writes a byte that belongs to no UTF-8 character as a zero byte and two digits from `0` to `9` and `a` to `f`, such as `"caf\u{0}e9"`. Every function of `fs` that takes a path understands that.

- A name has one spelling. A path with any other zero byte, or with one that hides what is text, is refused: `open_under` says `denied` and the others fail. So a check that looks for a `/` or a `..` in a path misses none.
- `fs.name_bytes(path)` gives the bytes themselves, or `none` for a path that is refused. That is what another program understands.
- This is for `fs` alone. An argument of the program that is no UTF-8 ends it with 2 before `main` begins, and `argument 1 is not text` is all it says.

**Connections.** What `net` opens is used and closed as a file is.

- `listen` gives a `net.listener`, `accept` and `connect` give a `net.conn`. Both are linear, and `close` takes either.
- An address is a host and a port, such as `example.com:443`, `127.0.0.1:80` or `[::1]:80`. The addresses of a name are tried in turn. A listener on port 0 gets a free port, which `port` tells.
- `read` waits for the first bytes, and gives what there is, up to the number asked for. Nothing means that the other end sends no more; one can still write then. Asking for less than one byte traps.
- `read_all(mut c, limit)` gives all that the other end sends as text, if that is at most `limit` bytes. One byte more, and it fails with `too_much`. Whoever sends may be a stranger, so the limit has to be written, and the library never reads more than one byte past it. A limit below zero traps. `fs.read_all` has none, because files are the user's own and `fs.size` tells the length before.
- `write` ends when the system has taken all of it, which does not say that it arrived. Small messages are not held back to be sent together.
- A `net.conn` has two halves: `c.incoming`, a `net.reading`, and `c.outgoing`, a `net.writing`. `read` and `read_all` take the whole or its `incoming`, `write` and `finish` the whole or its `outgoing`, and `close` only the whole.
- Each operation asks for what it uses with `mut`. So one task at a time uses a half, and two tasks can use the two halves at once, as below. Nobody closes a connection, or a listener, while another task waits on it.
- A half stays where it is. Only `net` makes a `net.conn`, and nobody takes one apart, so its halves have one owner and end together.
- `finish` says that nothing more is sent, and one can still read. The other end reads what is left, and then nothing. A `write` after it is `disconnected`, even one of no bytes. To finish again changes nothing and is no failure. The connection still has to be closed.
- Cancelling loses nothing in silence. A `read`, `accept` or `connect` that happened at that very moment gives its result, and the task ends at its next wait. Otherwise nothing was read and nothing is open. What a cancelled `read_all` had read is gone, and so it is after `too_much`: the `limit` and one byte. In both cases one can still read what comes after that, and write.
- After a cancelled `write` a part may have been sent, and whatever came next would be read as the rest of it. So then each later `write` and `finish` is `disconnected`, while one can still read. If nothing had been sent, the half is as good as before. The next `write` tells which it was. A `write` that failed after a part is no different.

```lang
fn relay(r: mut net.reading, w: mut net.writing, out: channel.receiver[string], into: channel.sender[vec[u8]])
    fails net_err
    needs { suspend, par, alloc }
{
    try await nursery n {
        spawn(n, fn[mut r] {
            while true {
                let data = try await net.read(mut r, 4096)
                if len(data) == 0 { return }
                if not offer(into, move data) { return }
            }
        })
        spawn(n, fn[mut w] {
            for await text in out { try await net.write(mut w, bytes(text)) }
            try await net.finish(mut w)
        })
    }
}
```

It is called with `try await relay(mut c.incoming, mut c.outgoing, rx, tx)`, which leaves `c` whole to be closed. Without a function of its own, `with mut r = c.incoming { … }` gives a half a name that a task can capture.

**The network of a test.** In a `test`, and under `wave run --seed`, `net` opens no socket. Each test has a network of its own in memory: one computer that has only itself to talk to. A program sees there what it sees on a real one, by these rules.

- The computer is called `localhost`, `127.0.0.1`, `0.0.0.0`, `::1` and `::`, and has one set of ports for all of these. Any other host is `unknown_host`. A port at which nobody listens is `refused`, and one that is taken is `in_use`. Port 0 gives 49152 first and then the next one each time.
- One direction of a connection has room for 65,536 bytes that were not read. A `write` puts in what fits and waits for room for the rest. 128 connections wait at a listener, and the next `connect` waits before it is made.
- Operations are tried whenever the runtime looks at io and timers, and whenever no task is ready, in the order in which they began. That takes no time, so time moves only when none of them can go on. If then nothing is left to wait for, it is a deadlock, which names each operation.
- With a seed other than 0, each step of a `read`, `read_all` or `write` moves some of the bytes that it could, at least one. So a program that takes one `read` for one message fails under some seed. Without a seed all of them move.
- After the other end was closed, one still reads what it had sent, and then nothing. A `write` is `disconnected` at once. After the other end has finished it is the same, except that a `write` arrives.
- Whoever closes before reading everything cuts the connection: what it had sent is lost, and all that the other end does is `disconnected`. The same goes for a connection that waits at a listener when that is closed.

| It is stricter than a real one, or tells less | On a real one |
|---|---|
| A cut always loses what was on its way | It may still arrive |
| A `write` to an end that was closed fails | The first one may still succeed |
| Bytes arrive in no time, and nothing gets lost | Every operation can end in `unreachable` or `disconnected`, at any moment |
| No operation is ever `exhausted`, `denied` or `unreachable` | They happen, and a program that handles them has to be tried by hand |
| `::1` and `127.0.0.1` reach the same listener | A listener has one of them |

No seed makes an operation fail. If one did, a test could not say what must come out. The other end can close at any point of a test, which shows how a program takes that.

**Modules written in Wave.** `heap`, `deque`, `lists`, `parallel`, `bits`, `binary`, `bytes`, `utf8`, `text`, `numbers`, `whole`, `set`, `bitset`, `sorted_map`, `checksums`, `sample`, `encodings`, `json`, `csv`, `deflate`, `zip`, `tar`, `paths`, `url`, `pattern`, `template`, `lines`, `mime` and `http` are ordinary files that come inside `wave`. What would be a file of the program is one of the library, and that is all:

```lang
import heap
import term

type job = struct { due: i64, name: string } derives eq, order

pub fn main() needs { alloc, io.term } {
    var jobs = heap.new[job]()
    push(mut jobs, job(due: 20, name: "wash"))
    push(mut jobs, job(due: 10, name: "cook"))
    while len(jobs) > 0 {
        let next = pop(mut jobs)
        term.print(next.name)     // cook, then wash
    }
}
```

- A program that imports one has it among its files, so it is checked, compiled where it is used and cached like the rest. Whoever imports none pays nothing. Only `parallel.joined` and `parallel.sorters` are no such code. They come with the compiler, as the functions of `vec` do, since one moves elements that it knows nothing of, and the other asks what the machine has.
- `wave explain heap` shows its public types and signatures with their contracts and what is written above them. `context` and `facts` answer about `heap.pop` as about any function, and a trap inside names `std/heap.wave` and the line.
- Its examples and tests are run by whoever changes the library. It is not changed from a program, and no fix offers that.
- Whatever gives one of its elements away traps when it is empty, as the `pop` of a `vec` does, so one asks for its `len` before.
- What it promises about each call is an `audit` clause where a check would cost a good part of the call.

| Module | What | Cost of a step |
|---|---|---|
| `heap` | The least comes out first, by the order of the type: `new`, `from_vec`, `push`, `pop`, `first`, `len` | `push` and `pop` grow with the logarithm of the length |
| `deque` | A list that grows and shrinks at both ends: `new`, `push_back`, `push_front`, `pop_back`, `pop_front`, `at`, `mut_at`, `each`, `drain`, `len`. It also takes what must be used up | The same for every length, over many calls: when all places are taken, all move into a room of twice the size. Only a `push` allocates |
| `lists` | In a list in order: `find_place` for where something stands or would go, `merge` for one out of two, `is_sorted`. In any: `find_where` with a function, `find_least`, `find_greatest`, `sort_least` puts the least few in front, `reverse`, `keep` drops those that do not fit, `dedup` drops repeats that are side by side, `partition` puts those that fit in front. | `find_place` grows with the logarithm of the length, the others with the length. `sort_least` grows with the length, and at worst also with the logarithm of how many are wanted |
| `parallel` | `each_piece(v, size, f)` hands pieces of `size` elements to `f` on several cores, and gives the results in the order of the pieces, so a sum of fractions is the same on any number of cores. `map(v, size, f)` gives what `f` makes of each element, and `keep(v, size, fits)` a copy of those that fit, both in the order of the list; the first failure in that order counts. `sort(mut v)` leaves what `slice.sort` leaves, see Sorting on several cores below, and `sorters` says how many threads that may take. `joined(each)` takes a list of lists and puts them behind each other, on several cores from 2 MB on; what the elements own is moved, not copied, and until the end there is room for both. A list that is the only one with elements is the result as it is. The module stands apart from `lists`, since a program with threads pays for them wherever it counts and allocates | It grows with the length, shared out among the cores. A list of one piece stays on the thread of its caller |
| `bits` | Of a `u64`: `ones`, `leading_zeros`, `trailing_zeros`, `rotate`, `reverse_bytes`; of a `u32`: `rotate_32` | One instruction where the chip has one |
| `binary` | Numbers as bytes, `little` or `big` first: `u16_at`, `u32_at` and `u64_at` in a `slice[u8]`, `set_u16`, `set_u32` and `set_u64` over what is there, `put_u16`, `put_u32` and `put_u64` at the end of a list; the same for fractions with `f32_at`, `f64_at`, `set_f32`, `set_f64`, `put_f32` and `put_f64`; `varint_at` and `put_varint` for as many bytes as a number needs (LEB128), with `to_zigzag` and `from_zigzag` for those below zero. A place outside traps; a `varint` that is cut short or has more than 64 bits is a failure | The same for every number; as fast as the shifts written out |
| `bytes` | In a `slice[u8]`: `find_byte`, `find_any` for the first of a few bytes, `find_last_byte`, `trimmed`; `pieces` between one byte and the next and `fields` between spaces give parts to loop over | Grows with what is looked at, for the first two sixteen bytes at a time |
| `utf8` | `chars` goes through a `str` one character at a time, `count_chars`, `code_at` a place, and the `length_of` a character in bytes; of bytes that should be text, `valid_length` says how many are, and `repaired` puts `\u{fffd}` for what is not | Grows with the length |
| `text` | `before` and `after` a mark, `before_last`, `after_last`, `find_last`, `count_of`, `without_start`, `without_end`, `trim_start` and `trim_end` for a set of characters, `same_letters` compares without the size of `a` to `z`, `pad_start`, `pad_end`, `is_unseen` for signs that nobody would see as what they are, `quoted` as in a program with escapes for those, and `unquoted` | Grows with the length. `find_last` grows with the length of both texts multiplied, at worst |
| `numbers` | `parse_in` and `in_base` for bases from 2 to 36, `fixed` for so many digits behind the point | `fixed` is exact, so it grows with the size of the exponent |
| `whole` | `gcd`, `checked_power`, and `root` for the whole part of a square root, which `math.sqrt` alone gets wrong for large numbers | Grows with the number of digits; `root` is one square root and two divisions |
| `set` | Things of any type that has `hash` and `eq`, each once, in the order in which they came: `new`, `from_vec`, `add` and `remove`, which say whether they changed it, `contains`, `is_within`, `each`, `len` | That of a `map` |
| `bitset` | Whole numbers from 0 on, one bit for each up to the largest: `new`, `below`, `add`, `remove`, `contains`, `next`, `add_all`, `keep_common`, `remove_all`, `is_within`, `each`, in order, and `len`, which counts. Two that hold the same are equal | One number: the same for every size. The others go through 64 numbers in a step |
| `sorted_map` | A map that keeps its keys in order: `new`, `insert`, `entry`, `lookup`, `contains`, `remove`, `len`; `first`, `last`, `after`, `before`, `at_or_after`, `at_or_before`, which lend an item with its `key` and `value`; `each`, `each_from`, `each_between`. The order is that of the type, or another by `ordered.down` | A search grows with the logarithm of the length. To put one in or take one out moves up to 256 items, and now and then the list of all runs of so many |
| `sample` | Picks by chance, with a `rand.repeatable`: `one` of a list, and `places` for some of many, each choice as likely as the others. The numbers can be worked out, so what nobody may guess takes `rand.secret_range` | `places` grows with how many are picked, not with how many there are |
| `checksums` | Of a `slice[u8]`: `crc_32` and `adler_32`, which zip, gzip, png and zlib ask for, `crc_32_on` and `adler_32_on` for data that goes on behind what one of them was made of; `sha_256`, `sha_384` and `sha_512`, and for old formats the broken `sha_1` and `md_5`. For what comes in pieces, a `hasher` by `begin_sha_256`, `begin_sha_384`, `begin_sha_512`, `begin_sha_1` or `begin_md_5`, then `add` and `digest`. How many bytes that has is in the type, `hasher[32]` for a SHA-256. `hmac_sha_256`, `hmac_sha_384`, `hmac_sha_512` and `hmac_sha_1` show with a key that only two have who sent something, to be compared with `same_bytes` | Grows with the length, about as fast as the same in plain C for a SHA-256. The instructions that chips have for it are not used yet |
| `encodings` | Bytes as text and back: `to_hex`, `from_hex`, and `to_base64`, `from_base64` with the usual alphabet or the one for URLs, filled up with `=` or `bare`. A text that is wrong is refused with the place, and no two texts give the same bytes in base64 | Grows with the length |
| `json` | `parse` gives a `doc`, and `written` its text; `text_at`, `i64_at` and others for what stands at a place such as `ops[2].text`, `text_or` with something else where nothing does, `text_in` from a place on, `items` and `members` to go through; `set`, `add`, `set_member` and `remove_member`; the enum `json` for values that a program makes; a `reader` and a `writer` for one piece at a time, see JSON below | Grows with the length. A reader keeps the piece it is at, and one level for each list and object around it |
| `deflate` | Packs and unpacks by DEFLATE, `bare` or inside of `zlib` or `gzip`: `pack` and `unpack` for all of it at once, a `packer` and an `unpacker` for one part at a time, see DEFLATE below | Grows with the length, whatever the data. An unpacker keeps up to 128 KB of what came out, and the part it was given. A packer takes about 1 MB |
| `zip` | Archives: `list` with limits, and `unpack` or `open_entry`, `next` and `unpacked`; a `writer` with `add`, `add_folder` and `finish`, see Zip below | A list grows with its length, and a little more for sorting the names |
| `tar` | Archives in parts: a `reader` with limits and `give`, `next`, `current` and `data`; a `writer` with `add`, `add_folder`, or `begin` and `write`, and `finish`, see Tar below | Grows with the length. A reader keeps the part it was given and the names, and never room for a size it was only told |
| `paths` | Paths as text: `join`, `name`, `folder`, `ending`, `clean`, `relative`, `is_within`, `stays_below` for a name that came from elsewhere, and `matches` for a pattern with `*`, `?`, `[a-f]` and `**`. A disk is not looked at, see Paths below | Grows with the length; `matches` at worst with the lengths of both multiplied |
| `url` | Addresses of RFC 3986: `read`, or `read_with_user`; `scheme`, `user`, `host`, `port`, `authority`, `address` for `net.connect`, `path`, `query`, `fragment`, `target`, `segments` and `pairs` decoded, `same_origin`; `join` for one that is relative; `with_path`, `with_pairs`, `without_fragment`; `encode`, `decode`, `read_pairs`, `write_pairs`. See Addresses below | Grows with the length |
| `files` | Whole files: `read_text` and `read_bytes` with up to 256 MiB, `read_text_up_to` and `read_bytes_up_to` with a limit of one's own, and `write_whole`, see Whole files below | Grows with the length. For a moment it may take twice the size of the file |
| `folders` | `new_walk`, `next` and `skip` go through all that lies below a folder, and `make` makes a folder with those around it, see Folders and what is in them below | A walk keeps the names beside the way to where it is, not the whole tree |
| `dates` | Days, with `new_day`, `parts`, `weekday`, `days_in`, `days_between`, `add_days` and `add_months`; times of day, with `new_time` and `parts_of_time`; `utc`, `moment_at` and `moment_of` between them and a `clock.moment`; `rfc3339`, `rfc3339_at`, `read_rfc3339`, `http_date` and `read_http_date`; zones, with `load_zone`, `read_zone`, `in_zone`, `short_name`, `moments` and `only`, see Dates below | A day is one number. To ask a zone takes a search in its list of changes |
| `pattern` | Regular expressions: `new` and `new_within` make a `pattern`; `is_in`, `find`, `all_in` and `replaced` use it on a text; `part_of`, `place_of` and `count_parts` are for the parts of a match, and `quoted` makes a pattern of any text. See Patterns below | At most the text times the pattern, for one search |
| `flags` | What a program is asked to do: a `program` with its `rows`, which are `yes`, `number`, `needed_number`, `choice`, `value`, `needed`, `maybe`, `some_of` and `at_least_one`; `read` the arguments, `tell` why the program stops, `wrong` for a mistake of its own; then `has`, `number_of`, `text`, `maybe_text` and `texts` by name. See Flags below | Looks through the rows for each argument and each question |
| `log` | A `logger` by `new(least, form)`, and `with_fields`; `say`, which writes a line, `line`, which gives it, and `is_on`; the fields `field`, `number`, `fraction` and `truth`, see Logs below | A line looks through the names in it for each of its fields. What a level costs that is off stands there too |
| `lines` | A `reader` for lines out of parts, with a longest line that is always said: `new_reader`, `give`, `next`, then `text`, `raw` or `raw_with_end`, and `number`; `rest` and `skip` for what is not made of lines, see Lines below | Grows with the length, however it is cut. A reader keeps up to about twice the longest line, and the last part |
| `csv` | Rows of a table out of parts: a `reader` by `new_reader(most, separator)`, `give` and `next`, then `count`, `field`, `fields` and `line`; `put` writes a row, and `is_separator` says what may stand between fields, see Tables as text below | Grows with the length. 30 MB took 75 ms, where Python's `csv`, written in C, took 340 |
| `template` | Texts with places in them, for pages, mail and settings: `read` takes all sources at once and finds what is wrong, `fill` puts the values of a `json` into one of them; in HTML each is made safe by where it stands, see Templates below | `read` grows with the length of the sources with their layouts, `fill` with what comes out |
| `mime` | What a file is: `of_path` by its ending, `read_type`, `parameter_of` and `write_type` for a `Content-Type`; forms with files by a `reader` with limits and `give`, `next`, `current` and `data`, and by a `writer` with `add`, `add_file` or `begin_file` and `write`, and `finish`; `safe_name` for the name of a file from elsewhere, see Mime below | Grows with the length. A reader keeps the part it was given, and at most the head of one entry |
| `http` | HTTP/1.1: `serve` and `serve_asking` for a server, `get` and `ask` for a client, see HTTP below. Under them as bytes: a `reader` by `new_reader(side, limits)`, `give` and `next`, then its `head`, `part` and `stays`; a `writer` by `new_writer()`, `put_reply` or `put_request`, `put_body` and `put_end`, see Messages of HTTP below; `asks_upgrade`, `put_upgrade`, `put_switch` and `rest` are for a connection that changes its protocol. For a connection with a wire between it and HTTP: `plain`, `linked`, `greet`, `transmit`, `receive`, `farewell`, `let_go` and `unlink`; `converse` and `converse_asking` answer its requests; who reads while something is written borrows the halves of a `link` and uses `unwrapped`, `transmit_on` and `part_size`. A server that does something else with connections is put together of `new_house`, `keep_door` and `core`; a client of `prepare` and `fetch` | Grows with the length. A head of 401 bytes took 0.6 µs, and 2 with Go's `ReadRequest`, which makes a map and a URL of it (a trial on a busy Mac) |
| `websocket` | WebSockets: `serve` for a server, and as bytes a `socket` by `new_server`, `new_client` or `new_open`, then `give` and `next`, `take` for the message, `send`, `send_ping` and `close`, `written` and `sent`; `request`, `close_code`, `is_between`, `is_over`, `code_of` and `defaults`. `accept` makes the reply to a handshake, `asks_for_one` tells one, and `attend` talks on a connection that has switched; `serve_room`, with `attend_room`, `heard`, `said`, `event`, `member` and `word_of`, is the server that speaks by itself | Grows with the length |

**JSON.** What is read is a `doc`: the text, and a list of where each value in it stands. What a program makes is a `json`, an enum with `null`, `truth`, `number`, `text`, `list` and `object`. Take the `doc` for all that is read, also to change a few things in it and write it again. Take the enum for values that a program builds, compares or keeps apart from their document. `"{d}"` writes either on one line.

```lang
import json
import term

fn main() needs { alloc, io.term } {
    let d = json.parse(r#"{"ops": [{"text": "new", "at": 7}]}"#) catch e {
        term.print("{e}")     // such as: line 1, column 19, at ops[0].text: expected a value
        return
    }
    let place = json.i64_at(d, "ops[0].at") catch e {
        term.print("{e}")     // such as: ops[0].at: expected a number, and there is nothing
        return
    }
    term.print("{place}")
}
```

- **A document** comes from `parse(text)`, which takes the text and keeps it, and `written(d, layout)` gives its text. `text_at(d, way)`, `i64_at`, `f64_at`, `truth_at` and `list_at` take out what stands at a way from the top, or say what is wrong with it. `text_or(d, way, otherwise)`, `i64_or`, `f64_or` and `truth_or` give `otherwise` where nothing stands or `null`, and fail like the others on a value of another kind.
- **A place** says where a value stands: `top(d)`, and what `place_at(d, way)`, `list_at` and the loops over `items(d, p)` and `members(d, p)` give. `text_in(d, p, way)`, `i64_in`, `f64_in`, `truth_in`, `list_in` and `place_in` go from there, and with an empty way they are about the place itself. `called(d, p, name)` takes a name that is data, and `kind_of` says what a value is. An error names the way from the place and the byte where that was written: `stars, in the object at byte 1204: expected a number, and there is nothing`. The byte is left out for what was put in later, and for what begins with a name that had an escape. The way from the top is not told, since the document would have to be searched for it.
- **Another document.** A place that is used with a document of another text traps. The two are told apart by 32 bits made of the text, so one of about four billion wrong pairs is not noticed. Two documents that were read from the same text cannot be told apart. Their places mean the same until one of them is changed; after that a value may be a wrong one.
- **Changes.** `set(mut d, p, v)` puts a `json` in the place of what is there, `add` puts one at the end of a list, `set_member` changes a member or adds it, and `remove_member` says whether there was one. Other places stay good, but for those inside of what was replaced or taken out, which tell what was there. All of that stays in memory until the document is dropped, also a secret; `written` no longer writes it. To take something out of a list, go through `copied(d, p)`, which gives a `json` and takes a call for each level.
- **The enum** is read with `match` and `member_called`, `kind_of_value` says what it is, and `written_value(v, layout)` gives its text. `doc_of(v)` makes a document of it. `from_i64`, `from_f64` and, for digits that are there already, `numeral_of` make a number, and `digits` gives those of one.
- **A step that counts**, such as `[900]` in a way, goes there from the first of the list, so go through a list with `items`.
- **How long.** A text of 4 GB or more is no document. Its entries can be read one by one.
- **A reader** comes from `new_reader` and gets its parts by `give`, or from `reader_of(text)` with all of it. `next` gives the kind of the next piece and `said` its text, `next_value` a whole value as a `doc`, and `read` the only one there is. `wants_more` says whether it waits for another part.
- **A writer** comes from `new_writer(layout)`: `open_list`, `close_list`, `open_object`, `close_object`, `write_name` before each value of an object, `write_text`, `write_i64`, `write_f64`, `write_truth`, `write_null`, and for a whole value `write_place` out of a document or `write_value`. `take` gives what was written so far and lets go of it.
- **Numbers** keep the digits they were written with. `i64_at` fails for one that is no `i64`, or that is written with a fraction or an exponent. `f64_at` gives the nearest one, and fails above the largest. None is rounded unless an `f64` was asked for.
- **Refused** is what is no JSON, and what readers understand differently: a name that comes twice in an object, half of a surrogate pair, what is no UTF-8, and anything but space behind the value. A mark for Unicode at the very start is passed over. With `r.doubled = last_kept` a reader takes the last value of a name, at the place of the first, and with `r.several = true` it takes one value after the other.
- **Depth.** More than 1,000 lists and objects in each other are refused, by a reader and by a writer, unless its `deepest` says another number. Neither reading nor freeing them takes a deeper stack.
- **In parts.** `json.new_reader()` knows no files and no connections. `next` gives `more` when it needs another part, and `give(mut r, part)` hands it over, cut anywhere, also inside a character. An empty part says that there are no more, as an empty `read` does. A piece that lies across two parts is given once its end is there, and never in halves, so a program that takes them from a stranger counts what it gives. `next_value` gives a whole value, and so the entries of a long list one by one.
- `next` does not see a name that comes twice, since it keeps none. Values do.
- What it answers to each file of the [JSONTestSuite](https://github.com/nst/JSONTestSuite) is in `tests/json/`.

**DEFLATE.** `deflate.unpack(data, gzip, 1 << 20)` gives the bytes that were packed, or fails with an `unpack_err`. `deflate.pack(data, gzip)` is the other way, and cannot fail.

- **How much may come out** is always said, since a few bytes of a stranger can unpack to a thousand times as many. What is beyond that is `too_large`, and none of it is kept.
- **Refused** is all that is broken, with the number of the byte where that shows: `broken(at, what)`. The checksums and lengths that zlib and gzip put behind the data are always compared. Nothing may follow the data, but in gzip further members, whose data then belongs together, and zeros.
- **In parts.** `deflate.new_unpacker(gzip, most)` works as the reader of JSON does: `next` gives `more` when it needs another part from `give`, `part` when `deflate.unpacked(u)` has some of the data, and `over` at the end. Until then what came out may still be wrong. After a failure `next` fails in the same way again.
- **Packing in parts.** `deflate.new_packer(gzip)`, then `write` for each part and `finish`. `take` gives what is packed so far and lets go of it, as that of a writer of JSON does. Where the data is cut makes no difference to what comes out.
- There is one level. What it packs is about as small as by level 6 of zlib. For each byte it looks at 35 places at most, so no data makes it slow without end. Where nothing has come again for 512 bytes, it looks at every eighth byte only, until something does.
- What needs a dictionary is refused, and none can be given to a packer.

**Zip.** An archive says everything twice, in a list at its end and at each entry, and programs that believe different halves see different files in it. `zip` believes neither alone.

- **Reading.** `zip.list(data, most)` gives the entries, each with `name`, `kind`, `size` and `time`, and `zip.unpack(data, e)` what is in one. For what is too long to be kept there are `open_entry`, `next` and `unpacked`, which give it in parts. The archive itself is one slice, since its list stands at the end and `fs` reads from the front only.
- **How much** is always said: `zip.limits(entries: 1000, each: 1 << 26, all_together: 1 << 28)`. The list is compared with that before anything is unpacked, and no entry gives more than the list says.
- **Refused** is an archive whose list and entries do not agree, whose entries lie over each other, that has two possible ends, or bytes behind its end. Checksum and length are always compared.
- **Names.** Each is the name of a file below some folder, written in one way only. `..`, `.`, `//`, a `/` in front, a drive such as `C:`, a backslash and a zero byte are refused, and so are two names that differ only in the size of letters from `a` to `z`, or a file that lies in another. Other letters are not compared like that, so on a Mac `É` and `é` can still meet. A name has to be UTF-8, whether the archive says so or not. `list_any_names` takes them all, to show them.
- **Links** have the kind `symlink`, and what is in them is where they lead. Nothing is followed, and nothing is written to a disk. A program that unpacks to one does it below a folder, see Files below a folder.
- **Writing.** `new_writer`, `add` with a name, the data, `stored` or `packed` and a time, `add_folder`, `finish`, and `take` as for a writer of JSON. The same entries give the same bytes, since the time is given: `zip.EARLIEST` where none matters.
- Archives and entries over 4 GB are read and written. Encrypted ones, several parts, and other ways of packing are refused by name.

**Tar.** `tar` reads and writes from the front in parts, mostly with `deflate` between it and the file. It knows `ustar`, the records of pax, and the long names of GNU when reading.

- **Reading.** `tar.new_reader(tar.limits(entries: 1000, each: 1 << 26, all_together: 1 << 28))`, then `next` gives `more` when it needs another part from `give`, `begins` for a new entry, which `current` shows, `part` when `data` has some of what is in it, and `over`. Only then the archive is known to be whole. A folder that only the names of others tell of counts as an entry. After a failure `next` fails in the same way again.
- **An entry** has `name`, `kind`, `size`, `time`, `mode` and `link`. The kinds are `regular`, `directory`, `symlink`, `hard_link`, `device` and `pipe`. Nothing is written to a disk, so a link, a device or a pipe is only made by a program that does it itself.
- **Names** go through the same check as in `zip`, `paths.stays_below`, and no two entries are one file or lie in what is no folder. A folder may come twice. A `./` in front is taken off, and the folder `.` itself is passed over. `new_reader_any_names` takes all names and links as they are, to show them.
- **Links.** A `symlink` may only lead to a place below the folder, with a `..` at its front only, and nothing may lie below one. A `hard_link` has to name a file that came before it.
- **Refused** is also what two readers would understand in two ways: a name that is said twice before one entry, records that go on behind their end, data at what is no file, and anything but zeros behind the end. An archive has to have an end.
- **Writing.** `new_writer`, `add` with a name, the data and a time in seconds since 1970, `add_folder`, `finish` and `take`. For what is too long to be kept, or is a link, there are `begin` with an entry and `write` for each part. Names and links are checked as in reading. The same entries give the same bytes. What has no room in `ustar` goes into records of pax.
- Files with holes are refused by name, and so are the kinds that only one maker knows. Who owns a file is not told.

**Paths.** `paths` works on the text alone, with `/` between the parts.

- `join("a", "/etc")` is `a/etc`: what is joined goes below the first, whatever it begins with. A `..` in it can still lead out, which `is_within` tells.
- To the system `a/..` is another folder if `a` is a link, and `paths` cannot know. So `clean`, `relative` and `is_within` are for names that nobody chose to deceive. What a stranger names is opened with `fs.open_under`.
- `folder("b.txt")` is `.`, which `fs` takes as it is. `ending(".profile")` is empty, and `ending("a.tar.gz")` is `.gz`.
- **Patterns.** `matches(pattern, path)` asks for the whole path. `*` and `?` never stand for a `/`, a part that is `**` stands for any number of parts, and `a/**` is what lies in `a` without `a`. There is no wrong pattern: a `[` that nothing closes is itself.

**Addresses.** `url` reads what RFC 3986 allows, less what two readers could take for two different addresses. Who checks an address and who uses it are often two programs, and an attacker looks for what they read differently. So nothing is mended:

```lang
import net
import url

fn dial(link: str) -> net.conn fails url_err | net_err needs { suspend, io.net.connect, alloc } {
    let u = try url.read(link)
    match url.address(u) { some(to) => try await net.connect(to), none => { fail url_err.no_host } }
}
```

- **Refused anywhere:** a `\`, blanks, control signs and ends of lines, letters that are not ASCII, and a `%` without two digits. Browsers send `|`, `[`, `{` and `^` in a query without a `%`, which the RFC forbids. Those are refused as well.
- **Refused as a host:** all but letters, digits, `-`, `_` and `.`, four numbers from 0 to 255, or an IPv6 address without a zone. A name whose last part is a number is none: some systems take `127.1`, `0x7f000001`, `2130706433` and `0177.0.0.1` for `127.0.0.1`. The RFC allows more here, such as `%41`, `a,b` and `[v1.a]`.
- **Refused as a port:** anything but 1 to 65535 without a zero in front. The RFC lets it be empty.
- **`http`, `https`, `ws` and `wss` have a host.** Browsers find one in `http:evil.com` and `http:///evil.com`.
- **A user before the host** is refused by `read`, since `good.com@evil.com` leads to `evil.com`. `read_with_user` is for the address of a database.
- **Letters.** The scheme and the host get small letters. Everything else stays as it was written, so two addresses that lead to the same place may differ.
- **Paths.** `path` is as it came, with every `..` and `%2e`. `segments` decodes each part after cutting, so one may hold a `/`, and it refuses `.` and `..`, also those written with `%` and those between two `/` or `\` that were: `..%2F..` is `dots`. What is decoded is text, or `not_text`.
- **`join`** follows 5.2 of the RFC and takes away `.` and `..`. It refuses a path that would then be read as a host. The result may be another server, which `same_origin` tells.
- **Pairs** keep their order, and a name may come twice: `?a=1&a=2` gives both, and which one counts is up to the program. A `+` is a blank there and nowhere else, and `;` separates nothing.

**Mime.** `mime` says what a file is, reads and writes the value of a `Content-Type`, and does the same with forms that have files in them, `multipart/form-data`. Mail is not in it.

- **By the ending.** `mime.of_path("a/index.html")` is `text/html; charset=utf-8`. The table is part of the module and the same on every system. For an ending that is not in it, or none, it is `application/octet-stream`, which a browser keeps and does not show. Nobody looks into the file.
- **A type.** `mime.read_type(value)` gives a `media` with its `name` and `parameters`, all names in small letters, and `parameter_of(m, "charset")` one of them. A parameter that comes twice is refused, and so is one in pieces (`a*0=`). `write_type` is the other way, and fails where a sign could end the line.
- **Reading a form.** `mime.new_reader(content_type, mime.limits(parts: 20, head: 4096, each: 1 << 24, all_together: 1 << 25))`, then `give`, `next`, `current` and `data` as for `tar`: `more`, `begins`, `part`, and `over`, with which alone the form is known to be whole. After a failure `next` fails in the same way again. Fields and files come in the same way, so the program says which it keeps in memory.
- **An entry** has the `name` of the field, `file` if a file was sent, and `kind`, which is what the sender says of it and no more. `file` is empty where none was chosen.
- **Names of files** have gone through `mime.safe_name`: folders and drives in front are taken off, of `/` and of `\`, each sign that nobody would see is a `_`, and `..` is no name at all. What is left is the name of a file below any folder. It may still be there already, or be one that a system keeps for itself, so whoever writes to a disk does best with names of its own.
- **Refused** is what two readers would understand in two ways: a name or a type said twice, blanks around a `=`, a line without a carriage return, text in front of the first boundary or behind the last, and a boundary whose line goes on. `filename*`, with letters in UTF-8, goes before `filename`, as in Go.
- **Writing a form.** `new_writer` with a boundary that nobody can guess, `add` for a field, `add_file`, or `begin_file` and `write` for what is too long to be kept, `finish` and `take`. `content_type(w)` is what the request says. A control sign in a name is refused, and so is a file whose name `safe_name` would change. `new_writer_by(boundary)` gives the same bytes each time.

**Whole files.** `files` is written with `fs`, for what fits into memory.

```lang
import files

fn renamed(path: str, from: str, to: str) fails fs_err | files_err needs { suspend, io.fs, alloc } {
    let text = try await files.read_text(path)
    try await files.write_whole(path, bytes(replace_all(text, from, to)))
}
```

- **A limit is always there,** since a path may lead to a file of a stranger, or to one without an end such as `/dev/zero`. What has more than `files.MOST` bytes, 256 MiB, fails with `too_large`, which names the limit. `read_text_up_to(path, most)` and `read_bytes_up_to` take another. Never more than one byte past it is read, whatever the file says about its size.
- `read_text` fails with `not_text` for what is no UTF-8.
- `write_whole(path, data)` makes a file or takes the place of the one that is there, by `create_temp` and `persist`, so what stands under Writing a file goes for it too. Whoever opens `path` finds the old one or all of the new one. Who may read it stays as it was, and a link stays a link.

**Templates.** A text with places in it, which `template` fills with values. A template is data and may come from a file, and nothing in one calls the program.

```lang
fn hello(name: str) -> string fails template_err needs { alloc } {
    let pages = try template.read(html, [template.source(name: "hello", text: "<h1 title=\"\{\{name}}\">Hello \{\{name}}</h1>")])
    try template.fill(pages, "hello", object([json.member(name: "name", value: text(copy name))]))
}
```

| | |
|---|---|
| `{{a.b}}` | The member `b` of `a`: a text, a number, or `true` or `false`. A value that is not there or `null` is a failure |
| `{{a or "none"}}` | This text if `a` has nothing |
| `{{if a}}…{{else if b}}…{{else}}…{{end}}` | `a` has to be `true` or `false`. `if has a` asks whether there is something: not `null`, an empty text or an empty list. `if a == "x"` compares a text, and `not` behind `if` turns any of them round |
| `{{for x in a}}…{{between}}…{{else}}…{{end}}` | Each item of a list, what stands between two of them, and what there is for none. The name is `x` up to the `end`, also in what is included there |
| `{{include name}}` | Another template, with the same values. It may include itself, such as for answers to answers, up to 64 in each other; one more is a failure |
| `{{inside name}}` | First in a page: it goes into the holes of that layout. `{{hole main}}…{{end}}` is one with what stands there otherwise, and `{{fill main}}…{{end}}` is what the page puts there. A layout may be inside of another |
| `{{"{{"}}` | A text as it is, here the two braces |

- **When it is read** everything is found that is wrong with the templates themselves, with the name, the line and the column. `fill` fails where the values do not fit, and gives no half of a page. It never leaves out silently what is missing.
- **`plain`** changes nothing. A value with the end of a line in it is a failure there, since in the head of a mail or in settings it would begin a line of its own. `{{lines a}}` takes one.
- **`html`** makes a value safe by where it stands, which is known when the template is read. A page has to end between tags, and so does what is included. Both ways of an `if` have to end in the same surroundings, and so does each round of a `for`.

| Where in HTML | What is written |
|---|---|
| Between tags, in a `title` or a `textarea`, in an attribute for text in quotes | `&`, `<`, `>` and both quotes as signs. `aria-…` and `data-…` are for text, unless the name has `url`, `uri`, `href`, `src`, `link` or `action` in it, which means an address |
| At the beginning of an address | The whole address, if it is `http`, `https`, `mailto` or without a kind, and `about:invalid` for any other |
| Further on in an address | Everything but letters, digits and `-._~` as `%2F`, also the `/`. For a path of several parts there is a `for` |
| In a `script`, where an expression stands | The value as JSON, also a list or an object, with quotes of its own: `f({{name}})`. In a script of the type `application/json` the same |
| In a `style` attribute | Only a number: `width: {{n}}%` |
| Anywhere else | The template is refused: in an attribute without quotes, one that runs code such as `onclick`, or one that is not known, in the name of a tag or an attribute, in a remark, in a `style` element, in a text, a pattern or a remark of a script; and at the beginning of an address from where code is loaded, such as that of a script or a frame |

- **htmx** is known, as `hx-…` and as `data-hx-…`. What `hx-get`, `hx-post`, `hx-put`, `hx-patch`, `hx-delete`, `hx-push-url` and `hx-replace-url` name is loaded into the page, so it is the address from where code is loaded; `hx-prompt` is text; `hx-confirm`, which htmx 4 runs if it begins with `js:` or `javascript:`, takes a value only behind text that rules this out: after blanks, something that neither is such a prefix nor the beginning of one, so `Delete {{name}}?` and not ` {{name}}` or `j{{name}}`; a character reference other than a blank counts as if it could go on with one. Every other one takes no value.
- **Other libraries** that read `data-…` are not protected, such as Bootstrap, which shows `data-bs-content` as HTML once `html` is turned on, or Alpine or htmx told to read them under a `data-` prefix of your own.
- **`{{unsafe body}}`** writes a text as it is, for HTML that was made or cleaned elsewhere. It stands only between tags. It is the one word to search for in a review: without it, no value makes a tag, an attribute, code or an address of another kind.
- **`about:invalid`** stands in a page where a value was no address that a page may lead to, such as `javascript:…`. The page is whole, and the link leads nowhere. Whoever wants to notice it checks the address where it comes in, with `url.read`.
- **In a script** `template` follows the code only as far as is needed to tell where an expression stands. Where a `/` could begin a pattern or divide, behind `${` in backticks, and behind a name with other signs than those of ASCII, it does not know, and refuses each place from there on. A value on its own is always understood: `const values = {{values}};`.
- **Whoever writes a template is trusted** with the page, though not with the program. A template from a stranger can put any script into a page. What a value may do is choose: with `/files/{{name}}` it can be `..`, and with `https://{{host}}/` any host.

**Folders and what is in them.** `folders` is written with `fs`, and holds the same in a `test`.

```lang
import folders
import fs

fn total(root: str) -> i64 fails folders_err needs { suspend, io.fs.read, alloc } {
    var bytes = 0
    var w = folders.new_walk(root)
    while true {
        match try await folders.next(mut w) {
            some(e) => {
                if e.path == "{root}/target" { folders.skip(mut w) }
                if e.kind == regular { bytes += await fs.size(e.path) catch _ { 0 } }
            },
            none => { break },
        }
    }
    bytes
}
```

- **Order.** `next` gives a folder and then all that is in it, and names in the order of their bytes. The folder that the walk began with is not given, and begins each `path`. `skip` leaves out what is in the folder that `next` gave last.
- **Links** are given as `symlink` and not followed, so every walk ends. Only one that the walk begins with is followed. Paths are looked up anew each time, so whoever swaps a folder for a link during the walk can lead it elsewhere. What a stranger may change is opened with `fs.open_under`.
- **What changes meanwhile.** A folder is read when the walk gets to what is in it. If it is gone by then, or no folder any more, nothing of it comes, and that is no failure. A file may be gone when it is opened, which `fs` tells then.
- **A folder that cannot be read** fails with a `folders_err`, which has its `path` and `why`. The next call goes on behind it. So does a folder whose path is longer than the system takes, which is 1,023 bytes on macOS and 4,095 on Linux.
- **Any depth.** Nothing calls itself, so no tree fills the stack.
- `make(path)` makes a folder and those around it that are missing. It is no failure if it is there, or if another program makes one meanwhile. Whatever else is in the way fails as `fs.make_directory` does, and what was made until then stays. It needs `io.fs.read` too, to see whether what is there is a folder.

**Dates.** A `dates.local` is what a calendar and a clock on a wall show, and a `clock.moment` is when something was. An offset from UTC or a zone leads from one to the other, and nothing in `dates` takes one for the other without it.

```lang
import clock
import dates

fn reminder(place: dates.zone, now: clock.moment) -> string fails dates_err needs { alloc } {
    let today = (try dates.in_zone(place, now)).local.day
    let at = dates.local(day: try dates.add_days(today, 1), time: try dates.new_time(8, 30, 0, 0))
    let when = match dates.moments(place, at) {
        once(m) => m,
        twice(first, _) => first,
        never(_, after) => after,
    }
    try dates.rfc3339(when)
}
```

- **Days.** A `dates.day` is in the years 1 to 9999 of the calendar of today, also before that was introduced, and there is no `day` that no calendar has: `new_day(2023, 2, 29)` is `no_such_date`. `parts`, `weekday` and `days_between` ask it, and a day is written as `2024-02-29`. Whatever would leave those years is `out_of_range` and no trap.
- **Months.** `add_months` gives the last day where the month is too short, so a month after 31 January is 28 or 29 February. A month after that is the 28th or 29th of March, and not the 31st: whoever goes on from month to month counts them from the first day.
- **Times.** A `dates.clock_time` ends at 23:59:59.999999999. A second 60, which RFC 3339 allows for the seconds that UTC has now and then, is `no_such_date`: a `clock.moment` does not count it.
- **RFC 3339.** `rfc3339(m)` is in UTC with a `Z`, and `rfc3339_at(m, offset)` as clocks show it that are `offset` seconds ahead. The form has whole minutes below a day, so any other offset is a `bad_offset` and is not rounded; some zones had seconds in theirs until 1972. A fraction has 0, 3, 6 or 9 digits, as few as lose nothing. `read_rfc3339` gives a `dates.stamp`, which is a `local` and its offset, and `moment_of` the moment. It takes a small `t` and `z`, no space for the `T`, and at most nine digits of a fraction. `-00:00` says that the offset is not known, and is read as 0.
- **HTTP.** `http_date` writes the form that a server has to write, and `read_http_date` reads the three that it has to understand. One has a year of two digits, for which it asks for `now`: it is the last such year that is not more than 50 years ahead. If the day of the week is another, it is `no_such_date`.
- **Zones.** `load_zone("Europe/Berlin")` reads what the system has in `/usr/share/zoneinfo`, and it alone needs `io.fs.read`. `read_zone` takes the bytes of such a file from anywhere: no number in it is believed before it was compared with what is there, and `not_a_zone` says at which byte it is wrong. Files that count leap seconds are refused. `in_zone` gives the `stamp` for a moment, and `short_name` what the time is called then, such as `CEST`.
- **Twice or never.** Where clocks are set back a time comes twice, and where they are put forward one never comes. `moments(zone, local)` says which it is: `once`, `twice` with both, or `never`. Then it has the moment before the change and the one after it that are off by as much as the clock jumped, so 2:30 becomes 1:30 or 3:30. `only(moments(z, l))` fails with `twice` or `never` instead. Nothing chooses in silence.
- Forms by a pattern, other languages and weeks by their number are not here.

**Logs.** A `log.logger` is handed to whoever writes a log. There is none that a program has anyway, so the signature of a function says that it may write one.

```lang
import log

fn answer(l: log.logger, path: str, millis: i64) needs { io.term, io.clock, alloc } {
    let mine = log.with_fields(l, [log.field("path", path)])
    log.say(mine, info, "answered", fn() { [log.number("ms", millis)] })
    if millis > 500 { log.say(mine, warning, "slow", fn() { [log.number("ms", millis), log.truth("again", false)] }) }
}
```

- **The line.** `time`, `level` and `msg`, then the fields of `with_fields`, then those of the call, as Go's `log/slog` has them: `time=2024-02-29T08:30:00Z level=WARNING msg=slow path=/a ms=612`, or in the form `json` one object. The levels are `DEBUG`, `INFO`, `WARNING` and `ERROR`, where Go says `WARN`. The time is that of `clock.wall` in UTC, written by `dates.rfc3339`; outside of the years 1 to 9999 it is the seconds of the moment. `line` is given the moment, needs no `io` and asks for no level, so a test can say what comes out.
- **Kinds.** `number` and `truth` have no quotes in JSON, nor has a `fraction`. An infinite one and what is no number are texts there, `"inf"` and `"NaN"`.
- **Nothing forges a line.** A message, a name or a text may be from a stranger. Ends of lines, `\"`, `\\`, all other control signs, blanks that are no plain one, and signs that nobody sees or that turn the direction of a text are written as escapes, in both forms. In the form `text` whatever is empty or has a blank, a `"`, a `=` or one of those signs stands in quotes. Letters that only look like others are left as they are, and so are U+FE00 to U+FE0F, which say how the sign before them looks.
- **No name comes twice.** A field gets `_2` behind its name, or `_3` and so on, where the line has that name already: `time`, `level`, `msg`, one of `with_fields`, or one of the same call. Go writes both, and then a reader of JSON takes one of them and does not say which.
- **At once.** `say` only reads the logger, so tasks and the threads of a `par for` share one. Each line is written whole to standard error; which comes first is open.
- **A level that is off.** `say` does not call the function, so no field is made and no clock is asked. That costs about 2 ns, for the call and the closure. Asking `is_on` before was not to be told from no log at all, which is for the innermost loops. A line that is made costs about 400 ns, without writing it.

**Flags.** A program says in a table what it can be asked, and `flags` makes of that both the help and every mistake.

```lang
import flags
import term

fn finder() -> flags.program needs { alloc } {
    flags.program(name: "find", version: "1.2", about: "Prints the lines that hold a text.", more: "", rows: [
        yes("-i --ignore-case", "take capitals and small letters for the same"),
        number("-j --jobs N", "how many files at once", 1, 64, 4),
        choice("--show WHAT", ["lines", "names", "counts"], "what to print of a file"),
        needed("TEXT", "what to look for"),
        some_of("PATH", "where; without one, the folder it runs in"),
    ])
}

pub fn main(args: vec[string]) -> u8 needs { io.term, alloc } {
    let asked = flags.read(finder(), args) catch why { return flags.tell(why) }
    term.print("{flags.text(asked, "TEXT")} in {len(flags.texts(asked, "PATH"))} places, {flags.number_of(asked, "jobs")} at once")
    0
}
```

```
$ find --help                              $ find --job 4 x
Prints the lines that hold a text.         find: there is no option "--job"; `--jobs` is near. `find --help` shows all
                                           $ find -j 99 x
usage: find [options] TEXT [PATH...]       find: `--jobs` is a number from 1 to 64, and not 99. `find --help` shows all
```

- **How it ends.** `tell` prints the help or the version and gives 0. A mistake goes to standard error, and gives 2. What the program finds wrong itself, `flags.wrong(finder(), "a path is empty")`, looks and ends the same.
- **What may be typed.** `-j4`, `-j 4`, `--jobs 4` and `--jobs=4` are the same, and `-il` is `-i -l`. Options may stand behind places, and `--` ends them. An option with a value takes what is behind it, whatever that looks like. `-` alone is a place, and so is `-5`, since no option is a digit. No long name may be cut short, or a new option could change what an old script means. An option with a value stands there once.
- **What was typed** goes into a message through `text.quoted`, so nobody can move the terminal with it.
- **Asking by name.** An option is asked for by its long name without the `--`, or by its letter if it has no other, and a place by its word. A name that is in no row, or that another function is for, traps and says which there are: `not_in_the_table(ignore-csae, [ignore-case, jobs, TEXT])`. The checker does not see it, so a test should get there.
- **A table that contradicts itself** traps in `read`, whatever was typed: a name that is there twice, a place that has to be there behind one that may be missing, a place behind the last there can be, a number outside of its own bounds, a `choice` of nothing, and an option that is not well written.
- **A word first,** as in `squeeze pack --quality 9 FROM TO`, is two tables. The first is read with the program's name and the word alone, and the second with all from the word on. The example of `packages/brotli` does so.
- `--help`, `-h` and, where the program has a `version`, `--version` are there anyway.

**Patterns.** `pattern` has regular expressions, with the syntax of RE2 and Go, and of several matches at one place it takes the one that Go, Perl and Python take.

```lang
import pattern

// "2025-11-30" becomes "30.11.2025", wherever it stands.
fn turned(s: str) -> string fails pattern.pattern_err needs { alloc } {
    let date = try pattern.new(r#"(?<year>\d{4})-(?<month>\d{2})-(?<day>\d{2})"#)
    pattern.replaced(date, s, fn[date, s](m: pattern.found) {
        "{pattern.part_of(date, m, s, "day")}.{pattern.part_of(date, m, s, "month")}.{pattern.part_of(date, m, s, "year")}"
    })
}
```

- **Time.** One search looks at each step of the pattern at most once for each byte of the text, and once more over a match that has parts, so no text and no pattern makes it stand still, as `(a*)*b` does elsewhere. That is why `\1` and looking ahead or behind are `not_offered`. `all_in` and `replaced` are one search behind another: with a pattern such as `a.*z|a` each may look to the end, so a long text from a stranger is cut into lines first.
- **Size.** `new` allows 2,000 steps and `new_within` as many as it is told. A letter is one step, `.` is eight, and `{n,m}` stands for its copies. What is written counts also where it stands under `{0}`. Of 220 patterns in Go's own library the largest takes 125, and of 1,199 in installed modules 1,475, for all names of colours; an address on the web takes 542. More is `too_large`, and so are more than 1,000 times and groups deeper than 200.
- **Speed.** Where each byte leaves only one way open, as in dates, `(\w+)=(\d+)` or a line of a log taken apart, a simpler engine is used, which keeps no list of ways. If it goes far in vain, the other one takes over, so the time stays as above. What begins with fixed letters is looked for like a word. The slowest are those where everything fits everywhere, such as `^.*failed.*$`: line by line that takes three times as long as in Go. Whoever only asks whether `failed` is there asks for `failed`.
- **Written raw,** as in `r#"\d{4}"#`, a pattern needs no second `\` and no `\{`.
- **Made once.** `new` takes far longer than a search in a line. A pattern is only read, so threads share one.
- **Parts** are asked for by name or by number, `"year"` or `"1"`, counted by their `(`. `part_of` gives the empty text for a part that the match got by without, and `place_of` gives `none`. A name that is not in the pattern traps and says which there are. The checker does not see it, so a test should get there.
- **Places** are in bytes, and a match never cuts a character in two. `.` and `[^a]` take a whole character.
- **What is there:** `\d \w \s \b` and their opposites, in ASCII as in Go, `[[:alpha:]]` and its like, `\A \z`, `(?:…)`, `(?<name>…)` and `(?P<name>…)`, `(?i) (?m) (?s)` for the rest of a group and `(?i:…)` for one, `*? +? ?? {n,m}?`, `\x7f`, `\x{263a}`.
- **Other than in Go:** `(?i)` knows only the letters of ASCII, and `\p{L}`, `\Q…\E`, `(?U)` and `\C` are `not_offered`. Of the patterns above 20 need one of these.
- **Checked** by `tests/pattern/compare.py` against the answers of RE2 that Go ships, and random patterns against Go and Python.

**Tables as text.** `csv` reads RFC 4180 out of parts, cut anywhere, and writes it.

```lang
import csv
import fs

// The sum of the second field in each row.
fn total(path: str) -> i64 fails fs_err | csv_err needs { suspend, io.fs.read, alloc } {
    var f = try await fs.open(path)
    defer await fs.close(move f)
    var r = csv.new_reader(1 << 16, ';')
    var sum = 0
    while true {
        match try csv.next(mut r) {
            more => csv.give(mut r, try await fs.read(mut f, 65536)),
            row => if csv.count(r) > 1 { sum += unwrap_or(parse_i64(csv.field(r, 1)), 0) },
            over => { return sum },
        }
    }
}
```

- **A limit.** `most` is how many bytes one row may have. Without it a single quote at the beginning of a file would take all of that into one field. A longer row is `too_long`, and says where it begins.
- **What is malformed is refused**, with its line and the byte in that line: `stray_quote`, `after_quote`, `unclosed`, `stray_return`, `not_text`. After it nobody knows where a row begins, so the reader fails in the same way from then on.
- **Python's `csv` takes more than the RFC.** `a"b` is that text to it, `"a"b` is `ab`, a quote that nothing ends goes on to the end of the file, and a carriage return alone ends a row. All four are refused here.
- **What the RFC does not say, or says otherwise.** A line may end without the carriage return. A U+FEFF at the very beginning is passed over. A separator is any one sign of ASCII but a quote and the ends of lines.
- **An empty line is a row with one empty field,** as the RFC has it. Go passes over it and Python gives a row without fields, but in a table with one column it is an empty value. Rows may have different numbers of fields, and `count` tells.
- **Blanks belong to a field,** and no field is a number or a date by itself.
- **`put`** ends a row with `\r\n` and writes quotes only where they are needed. A row with one empty field is `""`. A field that begins with `=` is written as it is, and an office program may take it for something to work out: whoever writes what strangers said for such a program has to see to that.

**Sorting on several cores.** `parallel.sort` cuts a list into eight parts, sorts each on a thread of its own, and joins neighbours until one is left. So that the last join is not the work of one thread, both runs are first cut where the parts of the result end. It needs no second list.

- **It is `slice.sort` where that is faster:** below 16,000 elements, on one core, in a test, and for whole numbers and `ordered.float` at any length. Those are sorted without comparing, and with eight threads 8 million of them still took twice as long. `sorters[t]()` is 1 then.
- **From two threads on it pays** for whatever is compared. A million texts of 14 bytes took 124 to 174 ms with one thread, 71 to 101 with two, 54 to 84 with three and 30 to 35 with eight; 16,000 of them 1.0 to 1.1, 0.8 to 1.1, 0.6 to 0.8 and 0.5 to 0.6 ms.
- **`map` and `keep`** begin to gain at two pieces. On one thread they take 5 to 20% longer than a loop with `push`, and with two about 0.6 of its time from 64,000 elements of cheap work on.

Measured on a Mac with an M2 Pro on which other work ran, the least and the greatest of five starts: `experiments/par/sorted.out`.

**Lines.** A `lines.reader` takes parts from anywhere, cut anywhere, and gives the same lines.

```lang
import fs
import lines

fn longest(path: str) -> i64 fails fs_err | lines_err needs { suspend, io.fs.read, alloc } {
    var f = try await fs.open(path)
    defer await fs.close(move f)
    var r = lines.new_reader(1 << 16)
    var most = 0
    while true {
        match try lines.next(mut r) {
            more => lines.give(mut r, try await fs.read(mut f, 65536)),
            line => { most = max(most, len(try lines.text(r))) },
            over => break,
        }
    }
    most
}
```

- **The longest line** has no default. One byte more, without the end, and `next` fails with `too_long` and the number of the line, and again whenever it is asked.
- **An end** is a line feed, with a carriage return in front of it or not, as for `lines(s)`. The last line needs none. `raw_with_end` tells which it was.
- **What is no UTF-8** is neither mended nor passed on in silence: `text` fails with `not_text` and the number of the line, and the next line can still be read. `raw` lends the bytes as they came, and `utf8.repaired(lines.raw(r))` is what mends them.
- An empty part says that nothing more comes, which is what `fs.read` and `net.read` give at the end.
- **Head and body.** `rest` lends what was given and not read as lines yet, and `skip` passes over a part of it. `http` reads the body of a message like that.

**HTTP.** `http.serve` answers the requests that come to a listener, and `http.get` asks a server for one thing. `examples/server.wave` and `examples/client.wave` are whole programs.

```lang
import http
import net

type settings = struct { name: string }

fn answer(m: http.message, s: settings) -> http.reply needs { alloc } {
    match http.path(m.head) {
        "/" => http.text(200, "this is {s.name}\n"),
        _ => http.text(404, "nothing here\n"),
    }
}

fn serves(l: move net.listener) fails net_err needs { suspend, par, io.net.listen, io.clock, io.proc, alloc } {
    try await http.serve(move l, http.server_defaults(), settings(name: "a server"), answer)
}

fn length_of(address: str) -> i64 fails net_err | http_err | url_err | timed_out needs { suspend, io.net.connect, io.clock, alloc } {
    len((try await http.get(address, http.client_defaults())).body)
}
```

- **What a stranger sends is read inside an isolate, and the connection stays with `serve`.** The work of a session reads requests and makes answers, and asks outside: write these bytes, then give me the next ones, see Work that waits. The answer to a request goes along with the question for the next one, and what came behind a request stays inside. A short request and its answer take one question; a long body or answer takes one more for each piece. If the reader or `answer` traps, or the session takes more than `memory` or works for longer than `work` without waiting, the isolate is gone with all that it had opened. The caller still has the connection: the client hears `500` if nothing of an answer had gone out, and else the connection is only closed. All others go on. Whoever wants to go on with the connection makes the page in an isolate further in, as `examples/server.wave` does.
- **What stays outside** is what a trap in one session must not take with it, and what may not trap itself: the socket, the deadlines, the `500` and the close, and with `https` s2n-tls and the thin code of Wave around it. A mistake there is one of the caller, and ends the server.
- **A reply** has a `status`, `fields` and a `body`. `text(status, words)` makes one of plain text.
- **`answer` may wait,** read files, open connections and start other programs. It has one task and gets to nothing that others change, see Work that waits. `serve` needs what `answer` needs and no more, and one that gets to C is refused where it is given (`E0503`), also if a package answers for that C. No limit holds for how long an answer waits, so one that asks somebody else puts that into `await nursery n within sec(5) { … } catch _ { return http.text(504, "too slow\n") }`.
- **The settings** are lent to each answer. They are of any type that is an `isolate.value`. Something that others change, such as a map, a count or a pool of connections to a database, is not reached from in there: that is what `serve_asking` is for.
- **`http.serve_asking(l, limits, settings, answer, outside)`** is `serve`, where `answer` can ask outside. `outside` stays with the caller, with what it captures, and `answer` is given a function that runs it for one question and gives a copy of its answer. Questions and answers are of one type each, such as an `enum`, that is an `isolate.value`. What changes is behind a `mutex`, since all sessions call `outside`, on all cores.

  ```lang
  import http
  import net
  import utf8

  type question = enum { add(string), list }

  fn answer(m: http.message, name: string, ask: fn(question) -> string needs { suspend, alloc }) -> http.reply needs { suspend, alloc } {
      match http.path(m.head) {
          "/add" => http.text(201, await ask(add(utf8.repaired(m.body)))),
          _ => http.text(200, "{name}: {await ask(list)}"),
      }
  }

  fn serves(l: move net.listener) fails net_err needs { suspend, par, lock, io.net.listen, io.clock, io.proc, alloc } {
      let notes = mutex.new("")
      try await http.serve_asking(move l, http.server_defaults(), "notes", answer, fn(q: question) {
          with mut kept = lock(notes) {
              match q { add(one) => append(mut kept, "{one};"), list => { } }
              copy kept
          }
      })
  }
  ```

  - **What holds while it asks** is what holds for `isolate.outside`, see Isolates. The time of `work` stands still, so a question may wait, for a channel or for another server, and no limit of `serve` ends one that never comes back: whoever wants one writes `await nursery n within …` in `outside`. Questions of different sessions run at once.
  - **Effects.** The caller of `serve_asking` needs what its `outside` needs, `lock` with it, and `answer` needs none of that. `outside` gets to no C, as `answer` does not: the sessions call it from the items of an `await par for`, on several threads at once, and no `extern` says that its C may run like that. A database, or any other C with a state, belongs to one task beside the server, which owns the connection and is asked over a channel: each question carries the sender of a channel with room for one, on which the answer comes back, and `outside` sends and waits. The queue in front of the owner is that channel, and whoever finds it full waits. A session that is cancelled while it waits leaves the question to be done, and the answer goes nowhere. `experiments/ports/rest/sqlite/rest.wave` does so with SQLite: a failure of the database is a `500`, a `201` is sent when the row is on the disk, and the owner ends once `serve_asking` has returned and dropped the last sender.
  - **A trap in `answer`** costs its client a `500`, as with `serve`. It never leaves a mutex held, since a block is left before the question is answered. **A trap in `outside`** is one of the server, which it ends.
  - **Memory.** A question lies in the session's `memory`, and so does the copy of each answer: one that does not fit ends the session with a `500`. What `outside` keeps, or makes on the way to an answer, is the caller's, and no limit of `serve` counts it.
  - **The end**, and a session that is cancelled: a question that is under way is called off, its `defer`s run, and then the session ends. One that has no wait in it runs to its end first.
  - `answer` needs no server in a `test`: it is given a function that is written there.
- **Limits.** `server_defaults()` gives all of them, and each may be set: 1,000 sessions on one core, 10 s for a head, 60 s for a body, 60 s until the client has taken a reply, 60 s of silence between two requests, 32 MB of memory for a session, what it reads included, and 1 s of work between two waits. That last one is time on the clock, and holds up everybody on the thread, but with less a busy machine or `wave run` would cut off a session that did nothing wrong. Each time counts for the whole and not for one part, so a client that sends a byte now and then is late as well. More connections than there may be wait until one ends. Nothing here counts what comes from one address, so a thousand slow clients of one can hold every place, each for as long as its limits say: what stops that is a proxy or a firewall in front.
- **What is refused** gets its status as a short text, and a second to read that. Then the connection ends. A reply that cannot be written, such as one with a line end in a field, is a `500`.
- **The end.** When the program is asked to end, `serve` closes the listener, gives who is there 5 s (`grace`), cancels the rest and returns. It is called on the first thread, since only that one hears of a signal.
- **A client.** `get(address, limits)` and `ask(method, address, fields, body, limits)` open a connection, send, read the whole answer and close it, within 30 s in all and with a body of at most 1 MB, which is what `client_defaults()` says. Any status is an answer. Nobody is sent on by himself: `examples/client.wave` shows how to follow a `location`. `https` is `not_built` here, since the library has no TLS: the package `https` asks such.
- **Not built yet:** bodies in parts, connections that are used again, and routes by a pattern.
- **`https`** is the package `https`, which puts the package `tls` between the connection and `http`. The connection and the state of TLS are outside of the isolate, and HTTP is read inside it. `https.serve(l, limits, chain, key, settings, answer)`, `https.serve_asking(…, settings, answer, outside)`, `https.get(trust, address, limits)` and `https.ask(…)` do what those of `http` do, with the same limits, times, refusals and end, and speak `http/1.1`. What the two do before they have agreed counts into the first head. A client that fails a handshake holds its place until the pause of `tls` is over. A failure of TLS is told to who asks, as `tls_err`, so a reply that is cut off without `close_notify` is no reply. No session is resumed. A program that uses it says `trust = ["tls"]`.
- **WebSockets** are the module `websocket`, RFC 6455 without extensions or subprotocols. Like `tls` it takes bytes and gives bytes, for a server and a client, so it goes with any connection. It checks the handshake, the masks and lengths of frames, the order of fragments, close codes and UTF-8 across fragments, and refuses a message above its limit, 1 MB as said by `defaults()`, before it is read.
- **`websocket.serve(l, limits, sockets, settings, answer, talk)`** is `http.serve`, where a connection for which `answer` gives `websocket.accept(m.head)` goes on in `talk`. The frames are read in an isolate, in which `talk` runs, and which asks outside to send what there is and to give the next bytes; the connection stays outside, as with `http.serve`. A mistake in there closes its connection with 1011, or without a close frame where a part of one was on its way. The session's memory holds a message that is sent twice over, once as it is and once as a frame. A connection that rests for `idle` is pinged, and after as long again closed. A message that has begun has `body` to come whole. When the program is asked to end, those still there after the grace hear 1001. `https.serve_sockets` is the same with TLS. A session in which the server speaks by itself is `serve_room`. Not built: that with TLS, and a helper for a client beside the bytes: it connects by `net.connect` and `http.linked`, and then `http.greet`, `http.transmit` and `http.receive` carry them, with `http.plain` or `https.through` between.
- **`websocket.serve_room(l, limits, sockets, room, waiting, settings, answer, talk)`** is `serve` for a server that also speaks by itself. `talk` waits for the next message of its client or the next item of its session's channel, whichever comes first, and says in one step what its client gets and what the room is told. What the room hears is an `event`: `joined(member)` with the session's number and the sender of its channel, and `told(word_of)`. The channel holds `waiting` items. Whoever sends uses `offer`, and decides what to do when it is full. Where a message and an item both wait, they take turns. Nothing of a message that has come in part is lost over an item, and the time limits hold as with `serve`. When the last sender of a session is dropped, the session closes with 1000. When the session ends, nothing can be offered to it, which is how a sender hears that its client has gone. `room` is closed once the server has returned. Each session has one task more, which only reads, a part ahead (see Nurseries), and what it has read and nobody has taken goes with the session. `examples/room.wave` is a chat.

**A server on several cores** has `most.cores = 4` in its limits, and nothing else changes. The default is 1, which stays on the thread that calls `serve`.

- **Who gets the next connection.** One task accepts, on the thread that calls `serve`, and gives each to the core with the fewest sessions. Among several of these it goes round. So nobody is given to a core that has work while another has none. The first is accepted once four cores are there, or all if `cores` is less, since so many items of the loop are sure to be under way. A core beyond those gets connections from when it has begun. What a session does is not seen: one that rests between two requests counts like one at work. A connection stays on its core.
- **Why not a listener for each core.** The system would deal the connections out without knowing who is busy, macOS does not do it at all, those that wait at a listener are lost when it closes, and `serve` would have to be given an address instead of a listener. What the one task costs is a waking for each connection and nothing for each request.
- **The thread that accepts** has sessions too. An answer that works there for long without waiting holds up those who come next, on all cores, for as long as that. So with several cores as well, work that takes longer than a fraction of a millisecond goes into an `await isolate.run`, which moves it to a helper.
- **`sessions` counts for all cores together,** and so does what it promises: at most so many connections, times `memory`.
- **The end** is heard on the first thread. The listener closes, and each core gives its own sessions the `grace`, all at the same time, and cancels the rest. `serve` returns when the last core is done.
- **`settings`** stay an `isolate.value`. Nothing in one can be changed by others, so all cores read the same one, without a copy or a lock. What is changed, such as a pool or a cache, is asked for outside of the isolate with `serve_asking`, and is something that threads may share.
- More cores than the machine has are of no use, and do no harm.

**Messages of HTTP.** Below that, `http` reads and writes the messages of HTTP/1.1 (RFC 9110 and 9112) as bytes. This part waits for nothing and knows no connection, so the same code serves on `net`, with TLS in between, and in a test.

```lang
import http
import net

// Answers each request on `c` with the length of its body.
fn converse(c: mut net.conn) fails net_err | http_err needs { suspend, alloc } {
    var r = http.new_reader(requests, http.defaults())
    var w = http.new_writer()
    var size = 0
    while true {
        match try http.next(mut r) {
            more => http.give(mut r, try await net.read(mut c, 16384)),
            head => {
                size = 0
                if http.waits(r) { try await net.write(mut c, bytes(http.go_on)) }
            },
            body => { size += len(http.part(r)) },
            end => {
                let text = "{http.path(r.head)}: {size}\n"
                try http.put_reply(mut w, http.asked_in(r, true), 200, [http.field(name: "Content-Type", value: "text/plain")], exactly(len(text)))
                try http.put_body(mut w, bytes(text))
                try http.put_end(mut w)
                try await net.write(mut c, http.written(w))
                http.sent(mut w)
            },
            over => { return },
        }
    }
}
```

- **`next`** finds `more`, `head`, `body`, `end` or `over`, the same wherever the bytes were cut. `part` lends a piece of the body without a copy, until the reader is asked or given more. After `end` the next message begins, and `over` says that none comes: the other side has ended, or `stays` was false, so that the connection is to be closed. `waits` tells whether the client waits for `go_on` before it sends the body. `is_idle` tells whether anything of another message is there.
- **`head`** has the `status` of a reply, `method`, `target`, `path`, `query` and `host` of a request, and the fields: `value_of(h, name)` for the first with that name, in letters of any size, and `count`, `name_at` and `value_at` for all. Nothing is decoded: `%2F` in a path is not `/`. A target is taken as it came, since browsers send `|`, `[` or `{` in a query as they are, and so it may be no address for `url.read`. Refused in it are blanks, control signs, bytes from 0x80 on, `#`, in the path a `\`, which some programs take for a `/`, and a path that begins with `//`, in which `url.read` and others find a host. Whoever checks a path asks what will open it: `/%61dmin` is `/admin` for `url.segments` and not for `path`. Files of a folder are given out by `fs.open_under(folder, join(url.segments(u), "/"))`, since no look at the text finds a link. `take_head` gives the head away to whoever keeps it.
- **Limits.** `defaults()` has 8,000 bytes for a line, 32,000 and 100 fields for a head, and 1 MB for a body; each may be set. A reader handed 512 MB, in eleven kinds of messages that never end, took no more memory than with 1 MB, which was 2 MB for the whole program.
- **What can be read in two ways is refused.** If two programs behind each other disagree where a request ends, a stranger can hide a second one in the first. So these are errors: two lengths, also if they agree, a length and a coding together, any coding but `chunked` alone, a line that ends without a carriage return, a carriage return alone, a blank in front of a colon or of a name, control signs, a length that is not only digits, and no `Host`, two, or another one than in the target. The reader then fails in the same way again and again, nothing behind is read, and the connection has to end. `status_of` says what the client is told: 400, 413, 414, 431, 501 or 505.
- **Go takes some of these**: a line feed alone, two lengths that agree, a length beside a coding, a line that goes on from the one before, blanks behind the size of a chunk, and text that is no UTF-8. `tests/http/core.py` has the list with the reasons, and asks Go the same: whatever is accepted here, Go accepts with the same head and body.
- **Chunks.** What stands behind the size of one is passed over, up to the limit of a line in all. Fields behind the last chunk are checked and dropped, and never join those of the head.
- **For a client** `asks(mut r, method)` comes before each request is sent, since the reply to `HEAD` tells a length and has no body, and since what came before the question is no answer to it. Replies such as `100 Continue` are passed over, five at most, and bytes that nobody asked for are `unasked`. If the connection ends before anything of the reply came, that is `over`, and after that it is `cut_short`. A body without length or chunks goes on until the end, and nothing says whether it is whole. No redirect is followed.
- **Writing.** The size of a body is `nothing`, `exactly(n)` or `chunks`. `written` lends what is ready to be sent, and `sent` empties it. `words_of` gives the words beside a status. More or fewer bytes than told are `wrong_length`. `Content-Length`, `Transfer-Encoding`, `Connection` and the `Host` of a request come from the writer alone, and giving one of them is `reserved_field`. A name or a value that would end the line is `bad_field`, so nothing that a stranger chose can begin a field of its own. After either nothing of the head is left in `written`. `asked_in(r, stays)` tells the writer what matters of the request: a reply to `HEAD` leaves the body out, and a client of version 1.0 gets no chunks but everything until the end. `for_refused()` is for a request that was refused. No date is written unless it is given as a field, see `http_date`.
- **Not here:** `CONNECT`, `Upgrade` and other codings, which are `not_built`. HTTP/2 is another protocol, see Roadmap.

**What comes next.** This is what the standard library of Go has for work in memory, against what is here. It stands in the order of building, and what is first is used by what follows.

| Go | Here already | To be written, or why not |
|---|---|---|
| `container/heap`, `container/list` | `heap`, `deque`. A list whose elements are taken out from the middle is a `pool` | |
| `sort`, `slices` | `sort` and `sort_by`, which keep the order of equals, `ordered`, `split`, `chunks`, `insert_at`, `remove_at`, `count`, `==`, `lists` | Whether any fits is `is_some(find_where(…))`, and a search in part of a list is one in `v[from..to]` |
| `math/bits` | `bits`, `whole`, shifts, `&`, `\|`, `^`, `~`, and `checked_` arithmetic | Turning the bits of a number round, and not its bytes, is left out until somebody needs it. The product of two `u64` in 128 bits is to come with what needs it |
| `encoding/binary` | `binary` | Whole structs, since no type is looked through while a program runs. A NaN keeps no pattern of its own |
| `bytes` | `same_bytes`, `find_bytes`, `bytes` | Pieces between longer separators: `find_bytes` in a loop |
| `unicode/utf8` | `utf8`, `string.from_bytes`, `string.view`, `string.from_code` | The check of UTF-8 on lanes is to come, with lanes that can be told which is greater |
| `strings` | `split`, `lines`, `words`, `trim`, `find`, `contains`, `replace_all`, `repeat`, `join`, `ascii_upper`, text in `{ }`, `text` | Letters outside of ASCII in the other size and without it are left out: they need tables that change with each version of Unicode |
| `net/url` | `url` | Addresses that are not strict, the user inside of a link unless it is asked for, and hosts with letters that are not ASCII |
| `path`, `path/filepath` | `paths`, `folders` | Paths of Windows |
| `bufio` | `lines`. `net.read` and `fs.read` give parts of any size, so nothing else needs a buffer around it | |
| `strconv` | `parse_i64`, `parse_f64`, text in `{ }`, `numbers`, `text.quoted` | A number for a smaller type is `parse_i64` and a comparison. Exponents such as `1.5e+07` are left out until somebody needs them |
| `maps` | `map` with `for`, `lookup`, `entry`, `remove`; `set`, `bitset`; `sorted_map` for keys in order | Two sets joined are `for x in b { _ = add(mut a, copy x) }` |
| `hash/crc32`, `hash/adler32`, `crypto/md5`, `crypto/sha1`, `crypto/sha256`, `crypto/sha512`, `crypto/hmac` | `checksums`, `same_bytes` | The instructions of the chip |
| `encoding/hex`, `encoding/base64` | `encodings` | Base64 that is broken into lines, without taking the ends of the lines out first |
| `encoding/csv` | `csv` | Lines that begin with a sign for a remark, and quotes that are taken as they come |
| `net/http` | `http` | Bodies in parts, and connections that are used again. Cookies, files and routes by a pattern come after it |
| `html/template`, `text/template` | `template` | Calling functions, variables, and values inside of a text or a `style` element of a page. |
| `mime`, `mime/multipart` | `mime` | The types that a system knows besides, other lines in the head of a part, all of a form at once with its files on the disk, and everything for mail |
| `encoding/json` | `json` | Reading into the types of a program, see Open |
| `compress/flate`, `compress/gzip`, `compress/zlib` | `deflate` | A faster level, and a dictionary. The name and the time in the head of a gzip are passed over, and none are written |
| `archive/tar` | `tar` | Files with holes, who owns a file, the numbers of devices, and writing devices |
| `archive/zip` | `zip` | Comments, the rights of a file, links when writing, and entries whose length is not known when they begin |
| `time` | `clock`, `dates` | Forms by a pattern, names of months in other languages, weeks by their number |
| `regexp` | `pattern` | Classes of Unicode such as `\p{L}`, capitals outside of ASCII under `(?i)`, several patterns at once, and texts that are no UTF-8 |
| `flag` | `flags` | Values from the environment or a file, and kinds of values of the program: it reads those from the text and says `wrong` |
| `log/slog` | `log` | Groups of fields, the place in the program, other levels, and lines that go elsewhere than to standard error: `line` gives them |
| `math/rand` | `rand`, `sample` | Numbers along a bell curve |
| `container/ring` | `deque`: what comes out in front goes in behind | |

**Being asked to end.** A system asks a program to end with a signal, and a server then wants to finish what it has begun. A task waits for that as for anything else:

```lang
import net
import proc

type ends = enum { asked(proc.wish) }

fn until_asked(l: mut net.listener) fails ends needs { suspend, io.net.listen, io.proc, alloc } {
    try await nursery n {
        spawn(n, fn[mut l]() { while true { await net.close(await net.accept(mut l) catch _ { continue }) } })
        fail asked(await proc.asked())
    }
}
```

- `proc.asked()` gives a `proc.wish` and needs `suspend` and `io.proc`. A wish is `stop`, `key` or `hung_up`: the signals `TERM`, `INT` and `HUP`. No other signal is given to a program.
- **There is no new way to end.** The block fails, the nursery cancels its tasks, and each runs its `defer` with the five seconds that a cancelled scope has. The exit code is up to `main`: other programs expect 143 after `stop` and 130 after `key`. Whoever wants to finish requests first lets only the part fail that takes new ones, and waits for the others. `http.serve` does that: it closes the listener, gives all who are there five seconds, and cancels the rest.
- **Only while somebody waits.** Before the first `asked` and after a cancelled one, `TERM` and `INT` do what they always do, which is to end the program. So a program that never asks is as before, and one that hangs before it asks can be ended.
- **The second one ends the program at once.** When the first `TERM` or `INT` is delivered, both do again what the system has them do. A cleanup that hangs is then ended by asking again, as people do.
- **`HUP` is kept.** Many programs read their settings again when it comes, and one that is still busy with that must not be ended by the next. So once a program has asked, `HUP` never ends it: one that comes between two `asked()` is given to the next, and several count as one.
- What a program was started to ignore stays ignored, such as `HUP` under `nohup`.
- Several tasks that wait all get the same wish. Of a `TERM` and an `INT` that come before any of them runs, the first counts.
- The handler notes which it was, writes one byte into a pipe and does nothing else, since hardly anything is allowed there. The loop of the thread that waits reads it. A handler that was there before, such as one of C, is put back afterwards.
- A key at the terminal reaches the children of the program as well. What they do about it is theirs.
- **Refused** in a library for other languages, where the process is not ours, in an isolate (`E0715`), and in the items of an `await par for` (`E0712`), since only the first thread waits for signals. That goes for the functions they call too. Work of an isolate may ask a function outside that waits for a signal.
- **In a `test`** no signal of the system counts. `proc.pretend_asked(sec(3), stop)` says that one comes after that time, and only the block of a `test` calls it (`E0616`). If it comes while nobody waits and would end the program, the test traps there. Under `wave run --seed` it is the real one.

Interfaces name the implementing type `self`: `interface kv { fn get(db: self, key: str) -> option[blob] fails net_err needs { io.net } }`. String escapes are `\n`, `\r`, `\t`, `\\`, `\"`, `\{` and `\u{…}`.

## Syntax tour

A word counter with a pure core and a thin io shell.

```lang
import fs
import term

fn is_letter(b: u8) -> bool
    example is_letter('a') == true
    example is_letter(' ') == false
{
    (b >= 'a' and b <= 'z') or (b >= 'A' and b <= 'Z')
}

fn tally(src: str) -> map[string, u32] needs { alloc }
    ensures len(result) <= len(src)
    example len(tally("a b a")) == 2
    example len(tally("")) == 0
{
    var counts = map.new[string, u32]()
    for w in words(src) {
        with mut n = entry(mut counts, w, 0) { n += 1 }
    }
    counts
}

fn load(path: str) -> string fails fs_err needs { suspend, io.fs.read, alloc } {
    var f = try await fs.open(path)
    defer await fs.close(move f)
    try await fs.read_all(mut f)
}

fn program() -> flags.program needs { alloc } {
    flags.program(name: "words", version: "", about: "Counts how often each word is in a file.", more: "", rows: [
        needed("FILE", "which one"),
    ])
}

pub fn main(args: vec[string]) -> u8 needs { suspend, io.fs.read, io.term, alloc } {
    let asked = flags.read(program(), args) catch why { return flags.tell(why) }
    let src = await load(flags.text(asked, "FILE")) catch e {
        term.print_error("cannot read {flags.text(asked, "FILE")}: {e}")
        return 1
    }
    for word, n in tally(src) { term.print("{word}: {n}") }
    0
}
```

- `tally` needs only `alloc`, so it cannot touch a file or a clock, and its examples mean the same on every run.
- `entry` lends a reference into `counts`. Nothing else can touch `counts` until its block ends.
- Removing `defer await fs.close(move f)` is a compile error, because the next `try` would leak `f`.
- `main` can read files and cannot write them, and its signature says so.

## Compiler

Each function body is an independent unit of work.

1. **Parse** each file into a flat tree in a `store`.
2. **Collect** types, signatures, contracts and interfaces in import order.
3. **Check** each body alone and in parallel: types, modes and holds, initialisation, linear exits at every `try`, `await` and `yield`, effects, contract cost and vacuity. The result is a typed tree with every name resolved.
4. **Interpret** examples and tests on that tree, several at the same time, on half of the processors and at most eight. Each has files, tasks and time of its own, and what `dbg` prints comes in their order. No further one begins while those that run hold more than 1 GiB together. None is stopped for that, so the result does not depend on how many run at once. When all of them grow to their 512 MiB at the same moment, `check` holds about 2.5 GiB on ten processors, and about 4 GiB at worst.
5. **Find what is alive** across each pause, from 0.3 on. State machines keep it in their frames. The other lowering, one thread per task passing a baton, does not need this step.
6. **Emit** C11, straight from the tree. Drops, defers, checks and pauses are written out in that walk, and there is no other IR. A long program is cut into pieces, which Clang compiles with `-O3`, as many at the same time, see "Caching".

### Abstractions without cost

The aim is the C++ one: a feature you do not use costs nothing, and one you use is as fast as the same thing written by hand.

| Feature | How it compiles | Extra cost |
|---|---|---|
| Generics and interfaces | One copy per set of types. Copies with the same machine code are merged | Program size and build time |
| Closures | The receiving function is copied for each closure, up to a size limit, then called through a pointer | None when copied |
| `for` over an `iter fn` | The iterator's body is expanded into the loop | None when it does not recurse |
| Views, modes, holds, effects | Exist only in the checker | None |
| `box`, `vec`, `defer` | The calls you would write in C | None |
| `append(mut s, "…{x}…")` and `term.print("…{x}…")` | The pieces are written into `s`, or into one line that the runtime keeps | None, but see below |
| Bounds, overflow and stack checks | See Vector code | Small, and listed by `facts` |
| `dyn`, tasks, isolates | At run time | Paid by the code that uses them |

- **It is tested.** Each abstraction in the library has a hand-written C twin. A release fails if the library version is more than 5% slower than the twin with the same safety checks.
- **A text that is only passed on is not made.** In `append(mut s, "…{x}…")` and `term.print("…{x}…")` every value between the braces is worked out first, left to right, then `s` is resolved, and only then is anything written. So a piece that fails, leaves, waits or traps does so while `s` is as it was. The one allocation left is for the room that `s`, or the line, has to grow by. A text of its own is still made when a value that is shown without a copy might look different by then: it comes from the variable that `s` is in, or a later piece may change it. A `show` of the program's own writes straight into `s` as well if all it does with its `out` is append. It may trap, so this holds only where the pieces after it are plain names, fields and numbers, and `s` is no element of a list. Any other of these makes a text of its own first, one for each value that is shown, or one for the whole. Every other `"…{x}…"` is a `string` of its own.
- **A length that the program says is passed on.** `v[at..at + n]` is `n` long, and Clang is told so once the slice is known to lie within `v`. So eight numbers read from `v[at..at + 8]` need no look of their own. It is `+` that gives this, since it traps where the sum does not fit, and not `+%`.
- **Clang chooses the instructions.** Branches, unrolling and registers are its job, guided by a recorded profile when there is one. The library contains no hand-placed branch hints unless a benchmark in the suite needs one. The compiler places one, for `heap`: an `if` that ends in the question which of two elements is greater, and only adds a number to a variable, does not jump, since nobody can guess the answer.
- **The library chooses the algorithms:** a pattern-aware sort, a map that probes groups of slots with vector instructions, branch-free binary search, and vector search over bytes.

### Vector code

A loop is written plainly, and the compiler shapes it so that Clang can vectorise it. What Clang cannot find by itself, such as a search that leaves its loop early, is written with `simd`, a module of the library. It names what is done to all lanes and no instruction of any chip.

- **Blocks.** A loop runs in blocks of up to 1,024 iterations. In a program with isolates each block begins with a look at their deadlines, and overflow is checked once per block where the delay rule allows it. A counter that only has small numbers added is looked at before a block, and cannot overflow in it.
- **Bounds.** One check covers the whole index range before the loop, when each index is a sum or a product of the loop's number and of what the loop leaves alone. If it fails, the loop runs with a check on every access, so the trap is the same.
- **Which loops.** So far a `for` over a range of `i64` or over a list, or `while i < end { …; i += step }` with an `i64` where the body changes neither `end` nor `step`. Its body only reads and writes numbers in lists and variables and chooses with `if`. One that calls, leaves or loops keeps its checks. So does one with sums of whole numbers that writes to a list it reads, unless it writes one element after the other, all at one index: then a block copies them first, up to 8 KB for each thread, and puts them back if it has to run again. `facts` still lists the checks, since the second copy of the loop has them.
- **Never negative.** A variable that starts at zero or more and only goes up is known never to be negative, so `while i < len(v)` alone proves `v[i]`.
- **No aliasing tests.** `restrict` tells Clang that a mutable slice overlaps nothing. It holds for the halves of `split` as well: a loop that writes one list and reads or writes another becomes a C function of its own, since Clang believes `restrict` only there. That goes for loops that change nothing but lists and need no look at overflow.
- **Reported.** `facts` gives each loop's vector width, or the reason it has none, taken from Clang's own remarks. A sum of `i64` on ARM64 is the exception: the runtime uses an instruction that Clang never picks, and `facts` gives the width of the version for other chips. An edit that loses vectorisation is therefore visible.

**Lanes in the source.** `simd.u8x16` is sixteen bytes that are worked on at once, a `copy` value like a number. `load(v, at)` takes them out of a `slice[u8]` and traps unless all sixteen are there. `splat(x)` is `x` in each lane, `equal` gives 255 where two lanes are the same and 0 elsewhere, `either` has the bits of both, and `first` is the number of the first lane that is not 0, or 16. All of them give the same on every chip, and in the interpreter. The library itself is written with them. There are no more types and operations than a module of the library uses, so more will come with it.

```lang
import simd

fn quote_in(v: slice[u8], at: i64) -> i64
    requires 0 <= at and at + 16 <= len(v)
{
    at + simd.first(simd.equal(simd.load(v, at), simd.splat('"')))
}
```

| Target | Default | Width |
|---|---|---|
| ARM64 | Baseline | 128-bit NEON |
| x86-64 | `x86-64-v3` | 256-bit AVX2, on 95% of PCs in [Steam's November 2026 survey](https://store.steampowered.com/hwsurvey/) |
| x86-64, opt in | `x86-64-v4` | 512-bit AVX-512, on 25% of them |
| x86-64, opt in | `x86-64` | 128-bit SSE2, for old machines |

The program checks the processor at startup and exits with a clear message if it lacks the target's instructions. A build may name several x86 targets: `wave build --cpu x86-64-v3,x86-64-v4` does, and in a package `cpu` in `wave.toml`. The whole program is then compiled once for each, and a small start that every x86-64 processor can run chooses once. `facts` measures the default target of the machine it runs on. Matrix units and GPUs are reached through FFI packages.

Some code does not vectorise: pointer and id chasing, hash probes, sorting with branches, and loops where each step needs the last one's result.

### Caching

- A checked body is keyed by its text, the signatures it uses, and the names it looked up and did not find. The last part catches a dependency that adds a name.
- A test result is keyed by the hashes of every body it ran.
- Files that import each other in a circle count as one unit, since none of them can be checked before the others.
- Constant calls are evaluated during `check` with a step limit, under their own key. A contract violation there is a compile error.
- Early cutoff: if a changed function keeps its signature, no caller is rechecked.
- **The C of a program is cut into pieces, and their object files are kept.** The key of one is its text, the version of `wave`, and all that Clang says it would do: which program it is, the target, every option, also those from the environment or from a file of Clang's own, and the folders of headers with the time of their last change. The headers of the system that it was made with are written down beside it and must still be the same. A program with less than 80 KB of functions is one file. A longer one has pieces of 40 KB or more, and about 64 of them at most.
- **The C of a package** becomes one object, and there is one record of what all of its sources were made of: every file that Clang read, with its size, its times and its place on the disk, and every place where it looked for a header, whether there was one or not. If all of that is as it was, the object is taken and Clang reads nothing. Where only the times differ, the content decides. A new header that hides another one is noticed, and so is a link that leads elsewhere. If anything else differs, Clang reads all sources again and compiles those whose text is new. There is no record where nobody can tell what Clang would do: a source with `__DATE__`, `#embed` or `.incbin`, a macro behind `__has_include`, or a header that was found by a name which none of the files has.
- **A short function is in every piece that calls it.** Clang can then build it in as if there were one file, and a change to it compiles all of these pieces. The others see each other's names and nothing else. The variables of the runtime are in the first piece alone, with the tables that say where each trap is, so a new line above a function changes only that piece.
- **A piece does not depend on what is around it.** Names come from what they stand for and not from a count, and each piece declares only what it uses. Where one ends is told by the names of the functions, so a new function moves no other end.
- **A call of C is known where it stands.** Its marks lead to a row of their own in the same piece, see "Where Wave's promise ends", and the linker puts the marks of all pieces together. So no table numbers the calls: one more compiles the piece that it is in, and the first one, which has its place. Only the first call of all compiles every piece, since the runtime is another one in a program that calls C.
- Results live in one folder per user, see "Where things live". Object files of programs, of libraries and of the C in `wave.toml` are kept there; checked bodies and test results are not yet.
- **C from `wave.toml` goes through the preprocessor in every build**, and the key has what comes out. So a changed header, a new one that hides another, and `__has_include` are all noticed. An object is made anew each time if its source has assembly with `.incbin` or `.include`, since Clang does not say what that reads. Two folders with the same C do not share its object, which names its folder for debuggers.

| JSON tool: C into a program (Apple M2 Pro, a busy computer) | All of it, s | After a change of one body, s | Processor time of four queries |
|---|---|---|---|
| One file | 0.78 | 0.86 | 1 |
| 4 pieces, as they are now | 0.44 | 0.29 | 0.98 to 1.00 |
| 8 pieces, the same way | 0.57 | 0.23 | 0.98 to 1.00 |
| 4 pieces without copies of short functions | 0.46 | 0.29 | 1.11 to 1.14 |
| 4 pieces, put together by ThinLTO | 0.47 | 0.41 | 0.99 to 1.03 |

With copies up to 500 bytes instead of 1,000 the queries take 7% longer, and with 3,000 no less. On an Intel i7-14700F with 28 threads, at a load below 3, a program of 20,396 lines in 45 files is checked in 0.7 s, where it took 3.5 before pieces and running examples at the same time. Building it takes 4.4 s instead of 16.9 with an empty cache, 1.8 after a change to one body, and 0.9 with none.

### Error codes

Each rule maps to one stable family: E01 types and lookup, E02 modes and moves, E03 holds, E04 linear exits, E05 effects and authority, E06 contracts and vacuity, E07 tasks and isolates, E08 packages and ffi.

### Keeping the compiler honest

- Every test runs in the interpreter, the thread lowering and the state-machine lowering. All three must agree.
- Emitted C is also built with address, undefined-behaviour and thread sanitizers. A report from an accepted program is a checker bug.
- Random programs run through the checker, and every error code has a program that it refuses.
- Debug builds overwrite the dead stack before each resume, which exposes a pointer kept across a pause.
- Known unsound or wrong results are published in a ledger with counts.

## Performance

These are projections, made before there was a compiler; what it reaches is below. Each kernel was written by hand in the C the compiler should emit. "Every operation" is the simplest correct output. "Per block" is what the vector rules above aim for.

| Kernel, ms | Plain C, no checks | Every operation | Per block | Rust release |
|---|---|---|---|---|
| Sum of `i64` | 0.48 | 3.79 | 0.98 | 0.59 |
| Add two `i32` arrays | 0.35 | 3.80 | 0.61 | 0.43 |
| Count a byte | 2.93 | 14.50 | 0.69 | 2.93 |
| Dot product, `f64` | 2.79 | 2.80 | 0.57 | 2.79 |
| Matrix product, 256 × 256 | 2.32 | 12.40 | 2.34 | 2.33 |
| Prime sieve to 5M | 9.9 | 11.6 | 11.6 | 8.8 |
| Heapsort, 300K | 12.2 | 14.3 | 14.3 | 14.0 |
| N-body | 11.4 | 12.9 | 12.9 | 11.0 |
| Integer map, 4M updates | 31.0 | 34.3 | 34.6 | 84.0 |
| Build and walk trees | 14.4 | 3.6 | 3.6 | 16.5 |

Best of 11 runs on one Apple M2 Pro. Rust release builds do not check overflow.

What `wave build` makes, against the same algorithm in unchecked C with the same Clang flags, on the same chip (`experiments/backend`, median of nine, processor time, on a computer that was busy with other work). "Alone" leaves out making the numbers or the text. "Before" is the compiler without the changes listed under the table.

| Kernel | Before, alone | Wave / C | Alone |
|---|---|---|---|
| Sum of 1M `i64`, as a loop or `sum` | 1.02, 1.01 | 0.98, 0.96 | 0.97, 0.96 |
| Dot product of 1M `f64`, as a loop | 1.00 | 1.01 | 1.01 |
| Matrix product, 256 × 256 | 1.05 | 1.02 | 1.02 |
| Prime sieve to 5M | 1.06 | 1.07 | 1.05 |
| Heapsort, 300K | 1.22 | 1.19 | 1.21 |
| Merge sort of 1M `i64` | 1.01 | 1.01 | 1.00 |
| N-body | 1.17 | 1.15 | 1.15 |
| Integer map, 4M updates | 1.09 | 1.02 | 1.02 |
| Counting 1M words in a map | 0.98 | 0.69 | 0.93 |
| Build, walk and free trees of boxes | 1.37 | 0.70 | 0.67 |
| The same trees in a `store` | 1.11 | 1.11 | 1.12 |
| A text of 100K lines, `append(mut s, "row {i}…")` | 5.07 | 0.75 | 0.73 |
| The same, one piece at a time | 5.47 | 0.75 | 0.74 |
| A calculator: tokens, tree, value | 1.06 | 1.07 | 1.07 |

Three rows compare vector code with vector code. C without it takes 5.6 times as long to add the arrays, 2.3 times to count and 3.3 times to sum.

| Kernel, vector code | Before, alone | Wave / C | Alone |
|---|---|---|---|
| Add two `i32` arrays of 16K | 8.03 | 1.50 | 1.59 |
| Count a byte in 1M, as a loop | 3.11 | 1.07 | 1.06 |
| Count a byte in 1M, as `count` | 1.05 | 1.05 | 1.05 |

- **What changed.** A simple loop over numbers runs without its checks first, one block at a time. Short pieces of text are copied without a call, digits are written in pairs, and a text whose size can be guessed grows once. The pieces of a text that is only appended or printed are written where they belong, which takes 46% off the processor time of a program that only prints lines. A search in a map no longer looks whether an entry is still there. Boxes in boxes are freed where they are found, up to sixteen deep. In a JSON query tool the work on texts and boxes saves 1 to 11%, by query, and `check` of that tool takes 0.34 s of processor time where it took 0.51, because the interpreter no longer copies a text to look at its bytes. Compiling it takes Clang 7% more instructions. An HTTP server takes 9.6 µs of processor time for a request, and the same in C 7.7. Before it was 9.7, which is no difference: nine tenths of it are spent in the system.
- **Where Wave loses.** The map goes through two tables, one by hash and one in the order of insertion, where the C has a single one that keeps no order. That takes about 1.7 times as many instructions, most of which overlap: about 4% more cycles. Its ratio moves between 1.01 and 1.06 on a busy computer. Heapsort keeps checks that no loop bound covers: its four indexes cost 2 to 5% each, and its sums 5% together. In N-body it is one test of `pair`, that the two indexes differ. It stands before the loads, so Clang cannot take them out of the inner loop; bounds and overflow cost nothing there.
- **Since the tables.** A `while` with an index is tried without its checks as well, and so is a total of numbers of any size. The sieve now takes 0.73 of the time of C alone, where the table has 1.05. The computer was busy (load 29 to 37), so this is a trial.
- **A loop that fills a list** asks for the room once. That goes for a `for` over a range or a list whose rounds are all sure to `push` to it: nothing in it leaves the loop or waits, and the loop does nothing else with that list. It gets room for what every round pushes, and never more than it would have grown to. Where each round pushes the same number, no `push` looks for room, and Clang can make vector code of it. What comes out does not change: a list that gets no such room grows as it goes, and so does each list in an isolate, where the room would count while early rounds may need it for something else. A push under a condition is not counted. For a million elements on an Apple M2 Pro, fractions went from 1.27 to 0.15 ns each, structs of 24 bytes from 3.18 to 0.36, whole numbers that are multiplied from 1.35 to 0.39, and texts that are copied from 14.3 to 13.1; C takes 0.15, 0.37, 0.24 and 17.3. The computer was busy (load 37 to 41), so these are trials.
- **The length of a list** is told to Clang with its bound: never more than 2^62 bytes of elements, which no chip has. So a length and a few more is a number. Of a text it is told that it is not negative; said of lists, that made some loops slower. A length that C gives is looked at where it comes in, and a sanitized build looks at every one.
- **What makes a room and fills it** stays out of its caller, and gets a copy of what it changes, which comes back after the call. So a list, a queue or a counter that it changes now and then need not lie in memory in the rounds between.
- **A number that is never below zero** needs half a check as an index. The compiler finds such numbers by how they are made: a constant that is not negative, a length, a parameter of which a plain `requires` says so, the number of a `for` over a range that starts at one, and what `+`, `*`, `/`, `%`, `>>`, `&`, `min`, `max`, `abs` and `if` make of them.
- **A search by halves keeps two checks in each step,** the sum `from + half` and the index. No bound of a loop covers them, and there is nothing else in a step, so `lists.find_place` takes 1.6 times as long as the same steps in C. It has no jump that depends on what is found, and so it takes a fifth less than C with the usual `if` for each half. Both are trials.
- **Trees win through the allocator.** C has the `malloc` of the system in every row, and Wave its own for blocks up to 1 KB (see Backend obligations). The same C on Wave's allocator takes 0.63 of its time for the trees, so there Wave would lose, at about 1.2. Real programs gain less than the trees and more than the other kernels: the JSON query tool takes 17 to 21% less processor time on a file of 20 MB and 7 to 9% less memory at its peak, and an HTTP server 5% less for a request. Clang takes about 12% longer to compile them. A program that freed a tree of 64 MB held 6.5 MB after it, and 19 MB with the `malloc` of macOS. Linux is not in these numbers.
- **One step of Clang is left out.** Apple's Clang 21 computes wrong numbers when it eliminates constraints, so Wave turns that step off (`tests/run/clang_umin.wave`). It would take the calculator to about 1.02. Clang 22 gives the right numbers for that test.
- **Short sums cost more.** With the numbers in the first cache, C adds as fast as the chip can and the check has nowhere to hide: 1.06× for 10,000 numbers, 1.2× for 1,000 and 1.5× for 300.
- **Other chips.** The sum above uses `sqrdmlah`, which ARM64 has from version 8.1 on. Without it the check costs 8% on this chip.

The same on x86-64, an i7-14700F at a load below 2, time against C, alone, in two runs, and in three more of N-body, of the `store` and of the two arrays:

| Kernel | Wave / C |
|---|---|
| Sum of `i64`, as a loop, and as `sum` | 0.98 to 0.99, 0.98 to 1.01 |
| Dot product, as a loop | 1.00 to 1.03 |
| Matrix product | 0.64 |
| Prime sieve | 1.03 to 1.05 |
| Heapsort | 0.64 to 0.65 |
| N-body | 1.00 to 1.02 |
| Integer map | 0.68 to 0.69 |
| Counting words in a map | 0.88 to 0.89 |
| Trees of boxes, and in a `store` | 0.51 to 0.52, 1.06 to 1.11 |
| A text of 100K lines | 0.48 to 0.53 |
| A calculator | 0.56 to 0.58 |
| Add two `i32` arrays, and count a byte as a loop | 0.94 to 1.06, 1.04 |

Wave loses with a tree in a `store`, and a little in the sieve and in counting a byte. Trees and texts gain from the allocator, as above.

The lengths are hidden from both. Wave reads them from a slice, and in C they go through an empty `asm`. Otherwise Clang carries a constant length into the C function, also into one that is not inlined, and unrolls the loop for exactly that many. That made C 8% faster in N-body, which it wrote out for five bodies, and 8% in the sums. Where both sides write a constant, such as the 256 of the matrix, both may use it.

- **Branching code** should run 10 to 20% slower than unchecked C.
- **Simple integer loops** should run about 2× slower than unchecked C with block checks, and 5 to 11× slower without them. Block checks are therefore part of the first release backend, not a later optimisation.
- **Three rows flatter the design.** Count and dot win through library algorithms that C and Rust could also use. The map uses a cheap seeded hash, while Rust's default resists deliberate collisions better. The tree is built once and freed at once, which is the best case for `store`.
- **Not measured:** x86 run time, tasks from the compiler, isolates, message copies, io, and scaling across cores. Clang does vectorise the block loops at 256 and 512 bits for x86.

### Loops on every core

`experiments/par/work.py` runs the same loops in Wave, C with pthreads, Go and Rust with rayon, all of them written simply. Milliseconds on an Apple M2 Pro. The machine was busy (load 10 to 14), so these are trials.

| Loop, on 1 / 4 / 10 threads | C | Go | Rust, rayon | Wave |
|---|---|---|---|---|
| Sum of 16M `f64` in pieces | 14.8 / 4.0 / 2.3 | 14.8 / 4.0 / 2.3 | 14.8 / 4.1 / 2.6 | 14.8 / 4.0 / 2.5 |
| `scale` of 32M `f32` | 2.6 / 2.9 / 2.2 | 10.5 / 4.6 / 2.6 | 2.8 / 1.6 / 1.8 | 2.8 / 1.5 / 1.4 |
| Matrix product, 512 × 512 | 20.4 / 10.5 / 5.9 | 43.9 / 17.5 / 10.5 | 20.3 / 5.7 / 3.8 | 20.0 / 5.8 / 3.8 |
| Items from 0 to 16,000 steps | 194 / 50 / 24 | 194 / 50 / 24 | 196 / 51 / 24 | 196 / 50 / 25 |

- **Go** uses no vector instructions, which is its gap in the second and third row. C starts its threads for each loop and hands out one piece at a time.
- **A loop costs** about 11 ns with one item, and on ten threads 1.4 µs with 10 empty ones and 13 µs with 1,000. Rayon takes 6 ns, 12 µs and 31 µs, Go 25 ns, 1.4 µs and 14 µs. A loop whose items take less time than that together is faster as a plain `for`.
- **Memory in the items.** `experiments/par/memory.wave` builds and drops trees of 8,191 boxes: 11 ms on one thread, 4.4 on four and 2.1 on ten. With the `malloc` of macOS it takes 27, 9.5 and 8.5. Lists of eight short texts take 25, 7.5 and 4.8 ms, and with `malloc` 43, 12 and 8.7. A trial too.
- **Sharing out the items.** `experiments/par/schedule.c` compares one item at a time, runs that grow, an even split, and an even split with stealing. Runs were at or near the best on every load but one: 200 loops over a thousand small items took 11.3 ms on ten threads, and 8.4 with the even split. The even split and stealing took up to seven times as long where the costly items stand at the end.

### A search tool

`examples/search.wave` against `experiments/search/search.c`, which takes the same steps except that it looks for text with `memchr` alone, `rg` 15.2, and `bgrep` 0.1.9, which is written in [Blood](https://github.com/anomalyco/blood). Milliseconds on Fedora 44 with an i7-14700F, the middle of eleven rounds, 1 / 4 / 8 / 28 threads. All but `rg`, which chooses while it runs, are built for x86-64-v3 (`experiments/search/race.py`).

| Search for a rare text | Wave | C | `rg` | `bgrep` |
|---|---|---|---|---|
| 13,990 small files, in memory | 41 / 18 / 14 / 15 | 48 / 19 / 14 / 11 | 43 / 18 / 13 / 12 | 32 / 14 / 9 / 14 |
| The same, contents on disk | 106 / 45 / 34 / 29 | 258 / 84 / 54 / 28 | 253 / 76 / 45 / 22 | 242 / 69 / 41 / 19 |
| One file of 222 MB, in memory | 38 / 30 / 30 / 31 | 103 / 47 / 39 / 39 | 27 / 27 / 27 / 28 | 25 / 14 / 11 / 11 |

- **How `find` looks.** After four places that only begin alike it looks for the two rarest bytes of the text at their distance, 64 places at a time, in plain C that Clang makes vectors of. The first column of small files was 55 before, and that of the large file 93.
- **Small files in memory.** `bgrep` is ahead up to 8 threads. It opens, reads and closes each file with one call each, and Wave needs more of them.
- **From the disk** the first columns are no fair race: the helper threads read up to 64 files at once, however many threads search. With all threads Wave and C are level, and the two others are ahead.
- **One large file:** `bgrep` reads parts of it on every thread. The Wave program reads it on one, and only searches on the others.

## Roadmap

There is one language, built in order. Every version is the same language with more of it switched on, and each one ends with a real program that could not be written before.

| Version | Adds | The program that proves it | It ships when |
|---|---|---|---|
| **0.1** Functions | The checker, the interpreter and the C backend | A calculator and a word counter, as native programs | Compiled and interpreted runs agree on every test, and the sanitizers stay silent |
| **0.2** The whole language on one thread | Accessors, iterators and the rest of the types; full contracts; speed | A JSON query tool in the style of `jq` | Random programs find no hole in the checker, and each library abstraction is within 5% of its C twin |
| **0.3** Tasks | `await` that really waits, nurseries, channels, atomics, networking | An HTTP server, and a file search tool that uses every core | Both task lowerings and the interpreter agree, and the thread sanitizer stays silent |
| **0.4** Neighbours | Exports, `hook`, C headers, packages, grants | A library called from C and Rust, and a window drawn through hooks | One real C library and one real interface framework are bound without a leak |
| **0.5** Isolation | Isolates, locks | A service that survives its own bugs | The proof in `Joined.lean`, which covers isolates, covers locks too |
| **0.6** Library | Data structures, algorithms, parallel work, formats and the network, as broad as Go's and written in this language; `wave ci` | A web server that sends its files compressed, and a tool that packs and unpacks zip files | Each part agrees with a known implementation on real and on broken data, and what still loses to C is listed |
| **0.7** Fewer words | Shorter ways to write what the library and the real programs repeat; the syntax is fixed at its end | The library and the real programs, rewritten | Each new form is paid for by lines that were counted, and hides no effect, copy, allocation, wait or exit. `check --fix` rewrites what was there before |
| **0.8** Editors | A tree-sitter grammar, highlighting and a language server | The library, worked on in two editors | The grammar and the compiler agree on every program here, and the server answers while a program is broken |
| **0.9** Itself | The compiler, rewritten in this language with contracts on every pass; `--prove`, to prove as many of them as it can | The compiler | It rebuilds itself byte for byte, and a list says which contracts are proved and which are only checked |
| **1.0** Promise | A real name, and stability | Everything above | Nothing in Open can still change the language |
| Behind 1.0 | Interrupts, `irq`, the `core` profile | `blink` on a board | A handler cannot change what `main` changes, on a board and not only in the rules |

**On Windows** `check`, `fmt`, `explain`, `context`, `facts`, `edit` and `run` work. `build`, `ci` and the commands of packages do not yet, nor does `run` of a program whose `main` needs `io.fs`, `io.net` or `io.proc` (`io` holds them), nor what `facts` asks Clang for: each is refused by name, with `E0001`.

### Rules for every version

1. **Nothing is half there.** A feature of a later version is refused by name, with `E0001`.
2. **Versions add.** A program that one version accepts means the same in the next. There are two exceptions. A hole in the checker is closed at once and listed. And the library may add a name that the program has: a function with the same first argument, or a type. That is then an error until the program renames its own, and never changes its meaning. While nobody depends on the language yet, a version may also break programs on purpose, if `check --fix` rewrites them. 0.3 does so twice: a type of the library is written with its module, and `move` is not written in front of a value that nobody has yet.
3. **One spelling from the start.** Where a later version changes how something runs, its final form is already required. File io is the case that matters: it is written with `await` and needs `suspend` in every version, and before 0.3 it simply never pauses.
4. **Everything runs twice.** From 0.1 on, every test runs in the interpreter and compiled. A disagreement stops the release. The one exception is a test that calls C: the interpreter has no C to call, and whoever wraps a C library has to be able to test it. So nothing compares what such a test does.
5. **Risk goes first inside a version.** Whatever needs a proof or a prototype is settled before the parts that depend on it.
6. **Syntax may change until the end of 0.7.** Since the JSON tool a change comes with a rewrite that `check --fix` applies. After 0.7 words and punctuation stay.

### Holes closed since 0.2 was published

Each of these was accepted. Those with an error code are refused now; the others are right, and work.

| What was accepted | What could happen | Now |
|---|---|---|
| Two tasks that each `await` a call of C that waits, with one `cptr` of C between them | C had one object, such as a connection, on two threads at once | `E0206`, `E0205`, `E0312` or `E0806`, for a `cptr` that is owned once or inside what is. A `cptr` that is copied still gets past: binding such a library with a linear type is for whoever binds it |
| `match move r` where `r` is only lent | The compiled program used or freed memory twice | `E0213` |
| `defer { if b { return 7 } }`, a `return` or `break` nested in a deferred statement | It replaced the function's result | `E0114` |
| An unhandled failure of a given function in a `defer` | The interpreter stopped with an internal error | `E0122` |
| A waiting body over an `iter fn` or `access fn` that recurses without `await box` | Frames with no fixed size | `E0703` |
| A closure that waits for the function it is written in, given to a call in a `box` | The same, so Clang refused the C | `E0703` |
| An extern whose `requires` names the length of a slice and asks for none, such as `len(p) >= 0` | C read past the slice | `E0802` |
| A clause that is true for every value of its types | It looked like a promise and was none | `E0601` |
| `catch e { }` | A failure was lost in silence | `E0115` |
| A function value that waits, called by several tasks at once, called again by what it is given, kept in a variable, or a method of a `dyn` behind a type parameter | A frame came from the heap and no signature said `alloc` | `E0502`, `E0503`, `E0113` |
| A given function `f` handed on to a parameter whose type says less than `needs { f }` or `fails f`, such as `fn(i64) needs {}` | A function with `needs {}` did io, a pause stood where none was allowed, and a failure stopped the interpreter | `E0503`, `E0122` |
| A variable that holds a function, lent as `mut` to a parameter whose type allows more | The callee put a function there that does more than the variable's type says | `E0110` |
| A function that does more than its type says, given back by `return`, chosen by `if` or `match`, or named by a `let` with a type | The same | `E0503`, `E0122` |
| A function in a `box`, handed on to a parameter whose type says less | The same | `E0503`, `E0122` |
| A function given to a method of a type parameter, `draw(x, f)`, in a function that says `needs { s.draw }` or `fails s.draw` | The name of the method hid what `f` does | `E0502`, `E0122` |
| A parameter called like an effect, such as `fn f(io: i64) needs { io.term }` or `fn f(io: fn(i64)) needs { io }` | The effect counted as what the parameter does, so callers of `f` did not see it | `E0502`, `E0118` |
| A constant that is linear, a slice or a `fn` | A linear value was used up twice, and Clang refused the C for the others | `E0203`, `E0201` |
| A constant that cannot be computed, such as `const a: i64 = 1 / 0` | The program trapped where it used the constant, or nobody ever heard of it | `E0615` |
| `needs { s }`, where `s` is a type parameter and no method is named | It allowed every method of `s`, and callers did not see them | `E0501` |
| A `return` in a closure given to `fn() -> t`, with another type than the final value | A value of one type was used as another, and a function hid what it does | `E0110`, `E0503`, `E0122` |
| A nursery whose tasks fail with `bad[i64]` and with `bad[string]` | A `match` on the failure took a value of one type for the other | `E0107` |
| `string.from_bytes` of no bytes, given to C as a `cstr` | C was given a null pointer, and the program crashed | The empty text has a place |
| `fail denied` or `denied =>`, where two enums of the union have a `denied` | It was the one of the first enum, and the other one went to `_` | `E0107` |
| A pattern with a dot and no values, such as `net_err.denied =>` | It was a new name, and matched everything | It matches that variant |
| `needs { s.draw }` or `fails s.draw`, where two interfaces of `s` have a `draw` | Callers counted what one of them does, and the other one ran | `E0118` |
| `fails s.draw` or `await s.draw`, for a type with a `draw` from another interface too | The C was that of the other one, and Clang refused it or the compiler stopped | Each is the method of its own interface |
| `try run[no_file, s](x, f)` in a function that says `fails s.run`, where `run[e]` fails with `e` | A failure left the function under the name of another type, and the interpreter stopped | `E0122` |
| `impl other for dyn[shape]` | Callers did not see the effects of its methods, and no program with a call of one could run | `E0108` |
| A function that does more than `fn(i64) needs {}`, given to a parameter `f` of that type, in a function that says `needs { f }` | `f` went on to a function with `needs {}`, which then did io | `E0503` |
| A pattern `bad.bad(n)` on the failure `e \| bad[i64]`, where `e` is a type parameter | `e` stood for `bad[string]`, and the text was used as a number | `E0107` |
| A `match` on the failure `e \| disk` that names only what `disk` has | No arm was there for `e`, and the interpreter stopped | `E0111` |
| The same on the failure `at \| disk`, where `at` is a struct | The interpreter stopped, and compiled it took another arm | `E0111` |
| `interface eq`, or `hash`, `order`, `show`, `int` or `number`, with methods of its own | `derives eq` counted as an `impl` of it. A call of such a method stopped the interpreter with an internal error, and callers did not see its effects | `E0102` |
| The same `needs { s.draw }` or `fails s.draw` in a function above the two interfaces | The rule of `E0118` did not see them, so the effect was hidden after all | `E0118` |
| `impl shape for square { }` above `interface shape` | Its methods were not asked for, and the interpreter stopped with an internal error when one was called. One with its methods was refused | `E0108`, and the order says nothing |
| An `impl` with `needs { f }`, or without `fails f`, for a method that says `needs { await f }` or `fails f` | `f` paused or failed where no `await` or `try` stood. The interpreter or the compiler stopped, or Clang refused the C | `E0503`, `E0122` |
| `needs { s.draw }` or `fails s.draw`, where no interface of `s` has a `draw` | It counted as nothing, so a clause promised what does not exist | `E0101` |
| A function type that is kept and does not say what it `needs`, such as a field `run: fnptr(i64)` | Nothing could call it, and the error came only at the call | `E0501` |
| `type a = struct { w: option[wrap[a]] }`, where a `wrap[t]` holds a `t` | The type has no size, and `wave build` did not end | `E0104` |
| `type big[t] = struct { next: option[box[big[vec[t]]]] }` | `wave build` did not end | `E0126` |
| Sixty types that each hold two of the next | Nothing unsafe, but `wave check` did not end | Each type is looked into once |
| `ok(s)` of a view, which a caught view gave its type, as in `if c { caught } else { ok(s) }` | The `result` held nothing, so `s` could be changed or freed while it was looked at | `E0312` |
| A public function that handed back a broken value inside a struct or an `option`, had one there as `mut`, or, interpreted, was generic over its type | The invariant was not looked at, and code that trusted it went on with a value that broke it | A trap |
| A public function that was cancelled while what it had as `mut` was broken | It handed the broken value back to code that trusts it | A trap |
| `f(x, bump(mut x))`, where `x` is lent and `bump` changes it | `f` saw what `bump` left, and not what stood there | `E0312` |
| `await par for i in 0..n { await f(i) }`, with a function `f` that is handed in and pauses | On several threads two items could use the same frame of `f` at once, a data race | Only the thread that made `f` takes its room, and `f` says `alloc` in its type: `E0503` |
| `x == y` and `x < y` on errors of two types that look alike, such as two ids or two structs | Interpreted they could be equal, or stopped the interpreter, and compiled they were not | They differ, and go by the names of their types |
| An `errdefer` that takes a value which was moved before it | The value was freed twice | `E0214` |
| An `invariant` about a `pub` field | A caller broke it, and nobody noticed before the next public function | `E0608` |
| `fs.persist` in the place of a file that its owner alone may read | The new file was readable for everyone, with the secret in it | It takes over the rights of the old one, and is its owner's alone while it is written |
| The same `import` twice | Nothing. It is listed because it was accepted | `E0902` |
| `row(v)[clear_all(mut v)]`, where a call lends what an index is taken of, and the index changes what it comes from | Memory was used after it was freed | `E0312` |
| `while used(move x) { }` | The value was moved, and freed, once for each round | `E0208` |
| `defer used(move x)` in a loop that is left by `continue` or `break`, where `x` is from outside | The same | `E0208` |
| A `spawn` in the condition of a `while`, of a task that changes something outside | Several tasks changed it at once | `E0708` |
| `made().size`, a part of a new linear value | The value was dropped, and nobody ended it | `E0402` |
| `while more() catch _ { break } { }` inside another loop | Interpreted it left the outer loop, and compiled the inner one, after freeing what the round still used | `E0121` |
| Characters that turn the direction of text, in a comment or a text | A reviewer read another program than the compiler | `E0002` |
| Tag characters and others that nobody sees, in a comment or a text | An agent read instructions that the reviewer did not see | `E0002` |
| Letters of any alphabet in names | Two names that look the same were two things | `E0002` |
| `array[i64, 9223372036854775807]`, and other types that no machine has room for | `wave build` stopped with a "mistake in `wave`" | `E0104` |
| `let a2 = pair(a1, a1)` and so on, each type twice the one before | `wave check` took time and memory without end | `E0104` |
| `1e999`, `1e-999`, or `1e60` as an `f32` | The program went on with infinity or zero | `E0106` |
| An example or a recursion that needs more memory than there is | `wave check` and `wave run` took all the memory of the machine, where the compiled program trapped | They stop, and say so |
| `vec[3]`, `array[u8, i64]`, or `n` itself as a type where `[n: int]` is declared | No value has such a type, and `check` said nothing until somebody called the function | `E0103` |
| `let g = gives` and then `g(loud)`, where `gives` and the function around it both say `needs { f }`, each for an `f` of its own with a limit | The one name stood for the other, and nobody saw what `loud` does | `E0502`. As a value, `gives` needs what the limit allows |
| A `par for` that work of an isolate reaches by a `fnptr` whose type says `par` but does not wait | Its threads went on after a trap in memory that was thrown away, and the program crashed | `E0715` |
| `isolate.outside(f)`, where `f` fails with a type parameter that has no bound | The error could hold a `blob`, whose count a trap in the isolate would make wrong | `E0714` |
| `isolate.outside(f)` in an isolate within another one, where `f` starts a task | A trap of `f` ends the isolate around, and the task went on in memory that was thrown away | `E0715` |
| A client of `http.serve` that reads nothing, and wants to hear `100 Continue` when its connection has no room left | It kept its place for as long as it liked, so as many of these as there are places kept everybody else out | Those bytes have the time of a reply |
| A request for `//x/admin` | `http.path` said `//x/admin`, and `url.read` of the same target found the host `x` and the path `/admin`, so a check with one let in what the other opened | `http` refuses it with 400 |
| `/..%2f..%2fetc%2fpasswd`, whose `url.segments` a server puts behind its folder | The part `../../etc/passwd` was not taken for one that leads up | `dots` |
| 8 KB of `a&a&a` as fields of one line of `log` | Each got one more `_` than the last, and looked through all names for each: 8 seconds, and 8 MB of output | `a_2`, `a_3`, and 1 MB takes 64 ms |
| 1 MB of `a&a&a` for `url.read_pairs` | Each looked for its `=` to the end of the text: 0.7 s for 32 KB, and four times that for twice as much | 1 MB takes 22 ms |
| An archive of 112 KB for `tar`, with 5,000 names of 2,000 folders each | They took 1.4 GB within all limits | A folder that only a name tells of counts as an entry |
| A pattern with a set of 4,000 characters, or 64 KB under `{0}` | 0.5 s and 55 MB until it was `too_large`, or free of any limit | 2.4 ms, and what is read counts |
| Blocks of ten bits for `deflate` | The tables for the fixed codes were made anew for each: 1.9 s for 250 KB | They are kept, and it takes 2 ms |
| JSON with a control sign beyond ASCII in a name, and a mistake behind it | The error had the sign as it was, for a terminal or a log | It is written as an escape |
| A parameter whose type has a limit, named as `await g` and handed on to one that is named without `await`, as in `fn() { await takes(g) }` | All that `g` does beside pausing was forgotten, so a closure that wrote to the terminal went where only `suspend` is allowed | `E0503` |
| A `move` or `mut` parameter that `needs` or `fails` names, given another function: assigned, also in a closure or a task, matched as `mut`, swapped, replaced, or lent to what stores there | The caller paid for what it gave, so a function without `needs` wrote to the terminal or paused without `await`, and a failure that no signature said stopped the interpreter with an internal error | `E0503`, `E0122`, `E0110` |
| `a(n) | b(n)` where the two carry different types | The second was taken for the first: an internal error in the interpreter, and C that was refused | `E0110` |
| A value in `data-hx-on:click`, `data-hx-vals`, `data-hx-get` or `data-sse-connect` of an HTML template, which htmx reads like the name without `data-` | The value was run as code, or chose from where htmx loads | The template is refused |
| A list of views, `[s[0..]]`, and `catch` of a call that gives a view | What it viewed could be changed or freed meanwhile, and the program used freed memory | They hold it, as the view does: `E0312` |
| `defer x[0] = 2`, or the rest of an `access fn`, after an array `x` was the value of a block or given to `return` | Interpreted the value that left was the changed one, so a constant differed from what the program computed | The copy is made first, as compiled programs do |
| A loop over `u64` numbers from below 2^63 to above it, with a number that grows by one in each turn | What the C told Clang of that number was false there, so the loop went on past its end, for ever or into a crash | Clang is told nothing of such a number any more |
| A `while` over `i64` with a step so large that 1,024 of them are more than an `i64` holds, over 1,024 turns or more | Compiled, where a block of its turns ends overflowed: as shipped the loop never ended | It is counted as a place in the whole of `i64` |

### What each version holds

| | 0.1 | 0.2 |
|---|---|---|
| Types | Structs, enums, `match`, `option`, `result`, generics with bounds, interfaces | `dyn`, raw text |
| Memory | Modes, holds, `from`, `with … else`, linear types, `defer`, `errdefer` | `access fn`, `iter fn`, `drain`, `split`, `chunks` |
| Library | `vec`, `map`, `string`, `store`, `pool`, `box`, `term`, `math`, files | `buf`, `blob`, reading directories, cutting and changing text |
| Functions | Closures passed down, constant calls | `move fn` |
| Contracts | `requires`, `ensures`, `changes`, `invariant`, `example`, `traps`, `test` | `audit`, `all`, `any`, tried inputs, `--mutate`, `--fuzz` |
| Tool | `check` with JSON errors, `run`, `build`, `explain`, `edit`, `fmt` | `facts`, `context` |
| Machine code | C with a check on every operation; calling C | One check per block, vector loops, several processor targets |

| Version | Holds |
|---|---|
| 0.3 | Nurseries, `spawn`, cancellation, deadlines, channels, `for await`, `par for` and `await par for`, atomics, signals, `net`, `clock`, `rand`, `env`, `proc`; the simulated runtime for tests |
| 0.4 | Programs of several files, `pub extern fn`, `hook`, `wave cc`, `wave bind`, packages with `add`, `update`, `outdated` and `publish`, the lockfile, `--lib` with `--for bun`, runtime grants, `accept` and the spec lock, merging edits by several agents |
| 0.5 | Isolates, `mutex`, fixed-size nurseries and channels |
| Behind 1.0 | `irq`, interrupts, the `core` profile |
| 0.6 | The library in the order serial, parallel, formats, network, which means HTTP/1.1, and TLS as a package around AWS-LC; `wave ci`; the action for GitHub, once there are ready-made downloads of `wave` |
| 0.7 | What is decided under Open about `derives`, and the forms that the counts ask for; the last changes of words and punctuation. Candidates from the first package around C: `..` when a linear struct is taken apart, a list as pointer and length in one, and numbers of C that belong together without an enum in the headers. From the examples once they had `flags`, by what cost most lines: a failure that is told and ends the program takes four, `catch e {`, `term.print_error(…)`, `return 1` and `}`; a struct names each field, also those that say nothing, such as `version: ""` and `more: ""`; and to read a whole file as text each program writes the same function of five lines, which is for the library and not for the syntax |
| 0.8 | The tree-sitter grammar with its queries for highlighting, `wave lsp` |
| 0.9 | `--prove` |
| Once the language is ready | HTTP/2 with HPACK, QUIC with HTTP/3, and gRPC, in this language and together. Their cryptography stays that of the TLS package |

### From the library to the compiler

- **The library comes before the shorter syntax.** Only much code shows what is repeated. What is shortened first and counted later is a guess, and each form costs whoever reads it.
- **Editors come after the syntax.** A grammar for highlighting is a third parser beside `src/` and `tools/parse.py`. While words still change, each change would have to be made three times.
- **The language server comes before the compiler is rewritten.** It asks a compiler for what a command line never does: an answer about a program that is half written, within a keystroke, and again after a small change. The passes of 0.9 have to be cut for that, so the need is met first. The first server stays thin. It hands on what `check --json`, `context`, `facts`, `fmt` and `edit` say already, and what it cannot do well that way is the list of demands on 0.9.
- **It also serves the rewrite,** which is the largest program that this language will have by then.

### The runtime under tasks

Sockets, waking and cancelling run on [libratev](https://github.com/xuckless/libratev), a C driver that offers one completion interface over io_uring, epoll, kqueue and IOCP. It fits because it already keeps the rules set here for C. Its licence is MIT or Apache-2.0, as the user chooses, and `vendor/libratev` holds the part that is used here. A program has it only if its tasks use `net`, `fs`, `term.read` or C that waits.

| This language says | libratev does |
|---|---|
| C receives numbers, never pointers it may keep | A driver is an integer handle; a stale one is refused |
| A cancelled read returns only when the kernel has let go of the buffer | The driver owns every byte the kernel touches, and copies out on request |
| The bookkeeping under tasks must be trusted as little as possible | Its shared bookkeeping is proved. Its code for each operating system is tested, not proved |

- **Files** run on the helper threads that waiting calls into C use, and so do name lookups. On Linux a task first asks for what the system has in memory, and only what is not there goes to a helper. The system does not say whether it has the names in a folder. So an item of an `await par for` on several threads lists a folder itself if the path is in memory and nobody else on its thread could go on meanwhile, and otherwise a helper does. A lookup cannot be cut short, so a cancelled `connect` lets go of it and does not wait. libratev would block the thread on kqueue and epoll, and has no files on Windows.
- **Buffers are copied**, never lent to the kernel. Up to 4 KB the difference was inside the spread. At 64 KB lending would save about a third, and it can come later without a change to the language.
- **Cancelling** calls the operation back and waits for its one answer: cancelled, or what happened. An echo server written by hand in C did this on macOS, clean under the address, undefined-behaviour and thread sanitizers (`experiments/async`).
- **Cores.** This is a matter of the runtime and the library, not of the language. A thread that runs tasks has a driver of its own, and no task is ever taken over by another thread. A program has one such thread, and one for each core from its first `await par for` on. A server on every core has one task that accepts and hands its connections through a channel to the items of such a loop, as `examples/cores.wave` does. The price is that a core with little to do cannot help a busy one.
- **Linux older than 6.10** gets epoll, which by libratev's own text keeps the same contract. Nothing here has been tried on Linux or Windows.

### The compiler in its own language

- **It writes C, as today.** Clang comes with `wave` anyway, for `wave cc`. Skipping the C would save little: Clang's `-O3` took 537 ms for the C of `examples/jq.wave`, and 497 ms for the same program handed over as LLVM IR.
- **It can be shipped as C.** Whoever has a C compiler can then build `wave` without having it already.
- **The Clang that ships passes every test here.** The step that Apple's Clang 21 gets wrong can then be switched on again.

### Order inside the real programs

The JSON tool comes first because it needs only text, enums and stores. A text processor in the style of `awk` is next, for the same reason. Search, file finding and disk usage wait for 0.3, since they need every core. Each is compared with the fastest existing tool, not only with the best known one, on published inputs, with its losses shown.

## Limits, costs and what is still open

### What is fixed and what may change

| Part | State |
|---|---|
| No stored references, no global mutable state, effects in signatures, traps end an isolate | Fixed. The proofs and most other rules depend on these |
| C through Clang, seeded maps, `store` as the default container for graphs, one memory order for atomics | Decided, unless the evaluation says otherwise |
| Syntax and keywords | Draft. The grammar is complete and parses, but words and punctuation can change until the end of 0.7 |
| Standard library names and signatures | Draft |
| Tasks, cancellation and channels | Designed. The hold rule under them is proved, and the queue and cancelling were tried by hand in C. How the threads of an `await par for` meet is played through in `tests/c/across.py`, and tried by `tests/par.py` under Clang's sanitizers, with delays where they meet; it is not proved. That 64 turns and five seconds are kept is tried by `tests/c/tasks.py` and `tests/net.py`, and not proved. Whether other numbers would be better is open |
| `mutex` | Built. A model of its rules is proved, apart from the one of references and tasks |
| Isolates and interrupts | Designed and reviewed, with no proof. Isolates are built; interrupts are behind 1.0 |
| `hook` | Built. Its protocol is proved, and one window of AppKit runs through it. Not yet reviewed, or tried in a whole framework |
| The questions under Open | Undecided |

### Not in the language

Stored references, struct views, lifetimes, global mutable state, code before `main`, user-defined effects and handlers, overloading, methods, macros, types computed by code, default arguments, stored closures, exceptions, unwinding, unbounded channels, custom allocators, `unsafe`, `assume`.

### Costs accepted

- **Ids instead of pointers.** Trees and graphs are written with stores. A wrong but in-range id or span reads the wrong data without a trap.
- **Runtime checks.** On a tight integer sum, overflow checks cost 6 to 8× when done on every addition and about 2× when done per block. See Performance.
- **Coloured functions.** Pausing functions say `suspend`. The gain is tasks with no stack, which `core` requires.
- **Copied results** of isolates.
- **No nested locks.** Code that needs two mutexes takes them together.
- **An unfamiliar language.** Models start near zero on languages they have not seen, and improve with compiler feedback. Familiar spelling and precise errors reduce this cost but do not remove it.

### Settled questions

| Question | Answer |
|---|---|
| Is the hold rule sound with coroutines? | Yes for the core calculus, proved |
| Are roots, `from` across calls, closures and `match` holds sound? | Yes for a core calculus, proved. Temporaries, `defer`, early `return` and epilogues are tested with random programs |
| Are `needs` clauses on private functions worth their tokens? | Yes. They cost 5% of the tokens in the examples. Without them, 19% to 69% of new effects inside private functions would change no public signature. Whether an agent questions the error or just adds the effect is still unknown |
| Do solvers discharge enough to matter? | Yes for index, range and call checks in code without loops. A function with a loop usually needs a loop fact first, and `audit` clauses often need lemmas. The gain is finding missing preconditions more than speed |
| Do the hold rules stay sound with tasks inside functions that return references? | Yes for the joined core, proved |
| Can a function do more than its signature says? | No for a core calculus, proved. The rest is tested with random programs |
| Do linear values survive cancellation and early exit? | Yes for the core calculus, also with tasks and nurseries, proved, given that an armed `errdefer` is an error at a normal exit |
| Should a `let` hold end at the last use of its name? | No. In the JSON tool, 1,279 lines, it would have accepted none of the 7 refused places by position, and 3 when followed along each path. The holds were too strong rather than too long: letting a read-only result leave its source readable accepts 3 as well, and the proof already covered it. One copy made only for the checker remains, which neither rule removes |
| How does a function say that what it is given never pauses? | It is so unless `needs` says `await f`. Assuming the worst put 43 marks on the JSON tool, for callbacks that never pause |
| Are arenas needed? | Not as a feature. `store` is an arena that is freed at once and has no escape problem. Reconsider only if profiling shows temporary strings dominate |
| Is generated C too slow to compile? | Not if units are chunked. One file per definition is. `check` never runs the C compiler |
| Does development need a backend of its own, beside C? | Time an unoptimised rebuild of the compiler in 0.9. If it takes over a second with the work split across cores and only the changed parts compiled, prototype one for ARM64 |
| How large do task frames get? | Bounded by the overlay rule and reported per function. On one Mac, a task that waits once takes 224 bytes, 112 of them the task itself. A consumer with a loop and a `defer` that waits takes 256, and its caller's frame comes on top. What a real server needs is not known yet |
| Do the tasks of a nursery run on several cores? | No. Only `par for` does, and `await par for` when its body waits |
| Can work move to a core that has nothing to do? | Yes, as long as it has not begun: a job in a queue, or a new connection. A library can do that with a queue for each worker. A task that has begun stays on its thread, since it may share data with its neighbours without a lock |
| Does the language need Zig's `comptime`? | Only constant calls. Types computed by code would break checking each body once |
| Which effect does using an open file or socket need? | Only `suspend`, since the parameter shows it. In `examples/echo.wave` this leaves `io.net.listen` on the two functions that do listen |
| How much of a real C header can `wave bind` handle? | Of 1,618 functions in zlib, SQLite and SDL, 42% need nothing by hand, 39% a decision, mostly about who owns a pointer and how long a buffer is, and 18% cannot be said. Callbacks, and a place where C puts a pointer, open about half of the last group (`experiments/bind`) |
| How are packages versioned? | Content hashes and minimum versions, with no solver. A registry waits for a second package author |

### Open

| Question | How it gets decided |
|---|---|
| Can a function fail before it calls a `move fn` it was given? Today it must call it on every path, because the closure may hold a linear value and its type does not say so | Count the cases in the JSON tool and the 0.3 programs. The candidates are a second type for closures that hold nothing linear, or keeping the rule |
| Can an `iter fn` wrap another one and keep scratch state of its own? | Write the JSON tool's reader as iterators and see whether it needs this |
| Is the name Wave usable? | Check trademarks, package names and the existing project, then keep or change it |
| Does the compiler reach the per-block speeds from ordinary source? | The first C backend runs the ten kernels and reports the gap |
| Does the map need a stronger seeded hash? | Test the chosen hash against crafted keys before tasks ship |
| Which vector types and operations does the library need beside those of `simd.u8x16`? | The map and a JSON reader are written with them. An operation is added when one of the two needs it, gives the same result on every chip, and loads from a list with a bounds check |
| Does the library get a multiplication without carries, as in PMULL and PCLMULQDQ? | Open, and decided with SHA and AES, since each asks for which chip a program is built. CRC-32 without it takes 16% of the time in which a gzip of text is unpacked, and 28% with JSON |
| Should `derives json` be built in, and may packages define their own derives? | Not now: the design, its cost and what decides it are under Suggested changes. Package derives only if a second format needs them |
| Is ending the process on a trap acceptable inside someone else's program? | Embed one real library in a C project, and measure what running it in an isolate costs |
| Do agents write this better than Rust or Go? | The evaluation below |
| Does the upgrade report help with packages by other people? It named what is wrong for six of ten chosen changes, see Upgrading, and for four only where to look | Two versions each of ten real packages, once there are any: count the changes that broke a user, those it named, and the lines that nobody needed |
| How does a grant become more than a step in the command line? `--accept` can be typed by an agent as well | Decide with the key of The spec lock: who holds it, and what a build server compares with |
| Can a package ship a rewrite, so that `check --fix` carries its users over a renamed function? | One of the ten changes under Upgrading was a new name, and `E0101` points at each place that has the old one. Only if real updates have many such. It must be data, never code |
| How does a user hear of a hole whose author is gone, and who may withdraw a version then? | Before 1.0. A public list, such as OSV, is a candidate |
| How does the user of a program choose the C library of the system instead of the sources in a package, so that the system patches it? | After the TLS package. The root would say `system = ["brotli"]`. `[c]` would keep the package's own C file apart from the sources that the system's library replaces, could list several libraries, and would name the lowest version, looked at in a build. Only what Clang finds by itself would do, and `wave.lock` could no longer say which C runs. It suits Brotli and SQLite, and hardly AWS-LC |
| Does TLS ask the keychain of macOS for the roots that somebody added there? `[c]` can name the framework | After the TLS package, which reads the file of the system, `/etc/ssl/cert.pem`. That one does not know them |
| How does Wave give C a pointer to a pointer into a list? Every stream interface of C moves one: `const uint8_t **next_in, size_t *available_in` | Today a small C function stands in between. The candidate is one parameter, `mut` and of a list, that stands for both: C gets the addresses of a pointer and a count that live only for the call, and Wave checks after it that the pointer lies in the list and the count fits, and gives back how far C went. It needs a way to say in the `extern` which two belong together, since no header does. Decide when the TLS package shows whether it saves its C file |
| Do hooks cover a real user interface framework? | One window, its painting and its clicks took 70 lines of C, `examples/window`, of which none is about hooks: they send messages to Objective-C. An audio stream is still to be tried |
| Are locks sound with the joined model? | `Lock.lean` proves them alone. Extending `Joined.lean` with them is what 0.5 still waits for |
| How should a loop state its fact for `--prove`? | Prototype: infer ranges first, then try an `assert` at the top of the loop body |
| Does a nursery need a way to end its tasks that is no failure? | Count the errors that the HTTP server of 0.3 declares only for that |
| Should a whole nursery be able to move to a core that has nothing to do? It could help where connections live long and grow busy later. It would have to share nothing with what is outside, and that would have to be checked | Only if a real server, with one isolate for each core and new connections given to the least busy one, still leaves cores idle while others are full |
| Should an isolate that is thrown away also end objects of C? `abandon = true` is reserved for a package that answers for its C. Only work that waits could have them. The compiler would put each `linear extern struct` on the list of what is closed, right after the call that makes it and with the room taken before that call, and take it off before the call that has it by `move`. The package would promise that between two calls no lock is held and nothing shared is half changed, that such objects can be freed in any order, and that the function that frees them does not wait, does no io and never calls Wave. A trap in a callback under C would still end the process, and memory of C would not count for the limit | Only if a package needs it once work can ask its caller. The connection and its object of C then stay with the caller, whose `defer` frees them |
| Should a program be able to talk with a child, and not only give it all its input at the start? Two tasks would need two halves of it, as with a `net.conn`, and a program that writes before it reads can lock up both | Only if a real program needs it, such as one that drives a debugger. A socket does it until then |
| Does the library create or truncate a file in place? It has only `create_temp` with `persist`, and `open_append`, so the port of go-junit-report asks what stands at `-out /dev/null` first. Not built | When a second program needs it |
| Does the library name the zone of this machine, and its host name? The same port reads `/etc/localtime` and `/proc/sys/kernel/hostname` itself. Not built | When a second program needs it |
| Can an option of `flags` be given several times? The same port takes `-p` out of the arguments before `flags.read`. Not built | When a second program needs it |
| Does an agent question a missing effect, or just add it? | Planted effects in the evaluation's repair tasks |

### Suggested changes

Designs that are thought through and not adopted. Each says what would decide it. Nothing here is part of the language.

**A fair wait for the first of several things.** Where a nursery lets a `net.read` race a `recv`, and both are always ready, the `recv` wins each time and the client is never heard. Until there is a form for it, one task only reads and hands on through a channel of one, so that both sides are channels. A form could look so:

```text
match await first {
    recv(outbox) => item { send_to_client(item) }
    net.read(conn) => data { handle(data) }
}
```

1. Exactly one side happens. The others have taken nothing, so nothing is lost.
2. It is fair: sides that are always ready take turns.
3. A side is one single step, such as one `recv`, one `net.read` or one `clock.sleep`. A function that may wait more than once is refused, since it could be stopped halfway. Rust's `select!` in Tokio takes such functions, and whether that loses data is for the programmer to know. Go takes only channels.

- **For:** a session that answers and also speaks by itself needs no task more. **Against:** it touches the checker, the interpreter and both lowerings, and `within` and cancelling already cover time limits and ending.
- **Decided by:** a second real program that needs it, or the memory of the tasks for many open connections.

**`derives json`.** A type says how it is read from JSON and written as JSON:

```text
type article = struct { id: string, user_id: i64, tags: vec[string], note: option[string] } derives json

let a: article = try json.read(d, json.top(d))
let v = json.value_of(a)
```

1. A member that is missing or `null` is an error, but for an `option`, which is `none`. So who has to tell the two apart, as a PATCH does, reads by hand.
2. An unknown member is passed over, since the other side may be newer.
3. A wrong type is the error that `json` gives today, with the way through nested types: `user_id: expected a number, and this is a text`. So is a number that does not fit.
4. An `enum` without values is its name as a text. An `enum` with values, a map whose keys are no texts, and linear or shared types are refused at the type.
5. On a `pub` type each field is `pub`, so that no private field becomes a promise.

- **Open:** a name that differs from the field's, or is a word of the language, such as `type`. It needs new syntax at the field, perhaps `kind: string as "type"`, and no other derive has any. Without it the derive is of little use for JSON of others.
- **For:** about two lines less for each field, and ten more for a type with lists or options. **Against:** the syntax for names, and by estimate 200 to 300 lines in the compiler and as many in `self/`, if it is made as source text for each type and checked like any other. By hand, reading a type with six fields, one a list and one an `option`, takes 19 lines.
- **Decided by:** the first real program with many types of JSON that others have shaped.

**The name of a constant where a number stands in a type.** `const SLOTS: i64 = 64`, then `array[u8, SLOTS]`, `digest[SLOTS]` and `nursery[SLOTS] n`, by one rule for all three. Today it is the number itself or a parameter such as `[n: int]` (`E0101`).

- **For:** a limit has one place where it is said and changed, and a name that says what it is for.
- **Against:** two things that are plain today need an answer. Two types are the same when their numbers are, so `array[u8, SLOTS]` and `array[u8, 64]` are one type until `SLOTS` changes, and a mistake then shows far from the constant. And what a `pub` signature promises would change with a constant that is perhaps not `pub`, so `spec.lock` has to hold its value and `publish` has to see the change.
- **Decided by:** how often `self/` and the ports repeat such a number. So far seldom: the ports write one, once, and of those in `self/` about half stand in `tables.wave`, which is generated.

**A table of texts as an argument.** `fn has(words: slice[str] from const, w: str) -> bool`: a list of views may be handed to a function where it is one that a constant holds.

- **For:** such a table has no root, so nothing has to be held for it, and what is read out of it lives as long as the program. Today `slice[str]` is refused as a parameter (`E0201`), so each function names its table.
- **Against:** a second place for `from`, on the way in, where it has only stood on the way out, and a list of literals that is written at the call would have to count as a constant or be refused.
- **Decided by:** a program that is clearly worse without it. So far there are two cases. In `self/fits.wave` five parameters became one table of a generic struct, about ten lines more. In the port of go-junit-report a helper of the tests takes `slice[string]` instead.

**Words that are reserved only where they mean something.** 60 words can be no name anywhere, also of no field and no label. Programs that wanted one:

| Where | Words |
|---|---|
| `self/`, a compiler, which has a part of its tree for each | `all`, `any`, `audit`, `changes`, `derives`, `ensures`, `example`, `fails`, `interface`, `needs`, `nursery`, `par`, `requires`, `test`, `traps`, `within`: 16. `failing`, `needed`, `audited` and `derived` stand for four of them |
| The two ports | `any` for a field, `fail` for a variant: 2 |

What the grammar says of each. This was read and not tried:

- **Free without a third token and without two readings:** `within`, since only it or `{` can follow `nursery n`. `all` and `any`, since a name behind them on the same line begins nothing else. `par`, by the `for` behind it. `test` and `interface`, since no name begins a declaration.
- **Free only with another rule for lines:** `changes`, `requires`, `ensures`, `example`, `traps`, `audit`, `fails`, `needs`, `derives`. A line that begins with one belongs to the line before, so `changes = 2` on a line of its own would be read as the end of the last statement. And `requires (x)` is a clause or a call.
- **Not free:** `nursery`, since `nursery[4]` is an element of a list until the name behind the bracket. `fail`, since `fail (x)` is a statement or a call.

- **For:** a word that is reserved everywhere costs every program, and more words will come. **Against:** a reader and an editor can no longer tell by the word alone, and a name such as `all` beside `all x in …` reads badly.
- **Decided by:** the count in real programs, before the syntax is fixed at the end of 0.7.

### The evaluation that could kill it

It can run once 0.2 is complete, since the tasks need no concurrency.

240 tasks: 80 single functions, 80 repairs with planted hold, effect and linear faults, 50 multi-file changes, and 30 impossible or underspecified. Arms are Rust, Go, and this language with and without its reference card. Two frontier models and one open model run three seeds each, and every task has hidden tests.

| Decision | Dropped if |
|---|---|
| The whole language | Hidden-test pass rate is 10 or more points below Rust, or tokens exceed 1.5× |
| Repeating `mut` and `move` at calls | It catches nothing extra and adds turns |
| `access fn`, `+%`, `with … else` | More than 5% first-try errors remain after the card |
| Definition edits | They fail as often as search and replace |
| The spec lock | It misses over 1% of planted weakenings, or blocks over 5% of honest changes |

240 paired tasks can detect a difference of about 10 points. Smaller effects need about 940. The thresholds are judgement calls, fixed in advance so they cannot be moved afterwards.
