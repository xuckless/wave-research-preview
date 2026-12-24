
# Language design spec  
2026-12-23 · @me  

## Thesis and goals  
The signature is the whole truth: a function’s signature states everything it can read, change, consume, do to the outside world, and promise. Three removals make that checkable one function at a time: no stored references, no global mutable state, and no implicit behaviour.  
This spec is the fifth pass over the design. The audit section lists the 77 holes found across six rounds and how each is closed; the sections after it are the design as it now stands.  
Four decisions are fixed. Structures hold spans and handles, never views. Every function writes its full signature. A trap ends one isolate, not the process. Concurrency is stackless tasks whose states are visible.  
| Goal | How the design delivers it | Where it stops |
| Memory safety at Rust’s level | Single ownership, references that end with the construct that made them, runtime-checked handles and bounds | Stale handles and bad indexes are caught when the program runs, not when it compiles |
| No borrow-checker hassle | References cannot be stored or returned, so there are no lifetimes; one lexical freeze rule replaces lifetime inference | Code holds spans and handles where Rust would hold slices and references |
| Typed effects | A closed, built-in set declared on every function | No user-defined effects and no handlers |
| Fast compile | Every function body is checked alone against signatures; no global inference, no macros | Generics are monomorphised, so heavy generic code still costs C compile time |
| Zero `unsafe` | No raw pointers and no unsafe block exist in the language | The runtime, the backend and any linked C are trusted |
| One language from microcontroller to server | Target profiles are allowed effect sets; tasks are state machines of known size that need no heap | Every pausing call is marked `await`, and its function `suspend` |
| Survives its own bugs and hostile input | A trap ends one isolate; channels are bounded; maps are seeded; deadlock and runaway loops are detected | A trap in the root isolate still ends the program |
| Agent loop | Contracts, `#expect` lines, generated tests, error traces, typed holes, and one `check --json` command | Contracts are checked and fuzzed, not proved |
| Code does what it says | No overloading, implicit conversions, exceptions, macros, default arguments, shadowing or globals | One implicit action remains: memory is freed at scope exit |

## Audit of the previous design  
The design has been audited in six rounds and 77 holes are closed. Rounds 1 and 2 cover the second-pass design and the fixes to it. Round 3 re-audits the spec against the four fixed decisions, and round 4 audits those fixes. Round 5 hardens the design for hostile input, long-running services and real tooling, and round 6 audits that. Holes that remain open are in the last section.  
| # | Round | Hole | Why it breaks | Fix |
| 1 | 1 | “A per-call overlap check is the only rule” | `with` blocks, `for` loops and closure captures also hold references | One lexical freeze rule covering all four constructs |
| 2 | 1 | No returned references | Users cannot write their own accessors or iterators, so every lookup copies | `access fn` and `iter fn`, which `yield` into the caller’s block |
| 3 | 1 | Two elements of one container | `swap(mut v[i], mut v[j])` cannot be proved disjoint | Compile error; `with mut a, mut b = v[i], v[j]` traps if `i == j` |
| 4 | 1 | `defer close(move f)` followed by use of `f` | A moved value is used after the move | `defer` schedules the consumption: the value stays usable but can no longer be moved |
| 5 | 1 | Commit or roll back | One `defer` cannot express both outcomes | `errdefer` for failure exits, explicit consumption on success |
| 6 | 1 | Assignment over a linear value | Overwriting silently drops a resource, and generic code does this freely | Forbidden; `replace` returns the old value; type parameters are non-linear unless declared `[t: any]` |
| 7 | 1 | Moving one field out of a struct | Leaves a half-dead value to track | No partial moves: destructure the whole value or use `replace` |
| 8 | 1 | Inferred effects on private functions | A body can no longer be checked alone | Every named function declares `needs`; `check --fix` writes it |
| 9 | 1 | `fail` as invisible control flow | A call can leave the function with no mark at the call site | Every failing call is written `try f()` or `f() catch` |
| 10 | 1 | “No `io` means deterministic” | False once threads and seeded hash maps exist | A `par` effect on threads; maps iterate in insertion order |
| 11 | 1 | “No interior mutability” | Channels and mutexes must mutate through read references | Exactly three runtime sync types may |
| 12 | 1 | Zero `unsafe` against containers | `vec`, `map` and `pool` need raw memory | One safe primitive, `buf[t]`; containers are written in the language on top of it |
| 13 | 1 | `#expect` needs running code | A C compile on every check is too slow | An IR interpreter runs `#expect` lines and tests |
| 14 | 1 | Contracts with side effects | A contract could change what the program does | Contract expressions must have an empty effect set |
| 15 | 1 | Stack overflow | Deep recursion with large frames can jump the guard page | Guard pages plus stack probes in emitted code |
| 16 | 1 | C undefined behaviour | Signed overflow, evaluation order and aliasing rules leak in through the backend | Checks emitted before each operation, temporaries for order, `-fno-strict-aliasing` |
| 17 | 1 | String literals | Views cannot be stored, so constant tables would allocate | `string` carries a static flag; a literal is a `string` that owns nothing |
| 18 | 1 | Print debugging | Effects forbid a print inside pure code | `dbg(x)` is exempt from effects and rejected by a release check |
| 19 | 1 | Weakened checks | An agent can pass the loop by deleting a failing `#expect` | `check` reports contracts and expects added and removed |
| 20 | 2 | `return` and `try` inside a yield block | The block was a callback, so the exit had to cross the yielding function | Replaced by hole 28: the block stays in the caller, so exits are ordinary |
| 21 | 2 | Interpreter and C backend may disagree | Two implementations of one semantics | Every test runs under both in CI; a mismatch is a compiler bug |
| 22 | 2 | Testing `io` code without handlers | Nothing can be mocked | A simulated runtime backend for tests: virtual clock, seeded random, in-memory files, loopback network |
| 23 | 2 | A trap aborts the process | One bad request kills a server | Closed by hole 29: a trap ends one isolate |
| 24 | 2 | Threads only | Ten thousand connections means ten thousand threads | Closed by hole 26: stackless tasks |
| 25 | 2 | Lexical freeze rejects `push(mut v, len(v))` | The argument reads `v` while `v` is passed `mut` | Arguments are evaluated to values first; references begin at the call |
| 26 | 3 | No concurrency model for network services | A thread per connection does not scale, and green threads were only a promise | A `suspend` effect, `await` at every suspending call, tasks compiled to state machines |
| 27 | 3 | A paused task holds references | That is a stored reference, which the memory model forbids | Task frames are second-class: made only by `await` or `spawn`, never moved, stored or returned |
| 28 | 3 | Yielding functions were a separate callback mechanism | Two lowerings to maintain, and an iterator could not be paused | `iter fn` and `access fn` are coroutines on the task transform; an iterator can be bound and stepped |
| 29 | 3 | Traps end the process | Decided: only an isolate should die | Isolates own their heap and receive only moved or copied data; a trap frees the heap and the parent gets `fail[trapped]` |
| 30 | 3 | Embedded targets | The runtime assumed a heap, threads and an operating system | Three profiles, each defined as an allowed effect set |
| 31 | 3 | No fixed-size array | Code without a heap has no sequence type | `array[t, n]` with an integer size parameter |
| 32 | 3 | Does `alloc` earn its place? | Most functions carry it | Yes: a function without `alloc` is what the core profile and fixed nurseries accept |
| 33 | 3 | An `access fn` that finds nothing | “Yield exactly once” cannot express a missing key | Return type `mut v?` may skip the yield and selects the caller’s `else` |
| 34 | 3 | Invariant over a public field | Outside code can write the field and break it unchecked | An invariant may mention only private fields |
| 35 | 3 | Who may add to a type’s namespace | Two packages could both define `push` for one type | Only the type’s module may; an interface is implemented once, beside the type or the interface |
| 36 | 3 | Equality, hashing and ordering | No macros exist to generate them | A built-in, explicit `derives eq, hash, order, show` |
| 37 | 3 | Ignored return values | A dropped result hides a missed step | Every non-unit result is used or discarded with `_ =` |
| 38 | 3 | Floating point | Fused multiply-add makes the interpreter and compiled code disagree | Strict IEEE evaluation with contraction off in both |
| 39 | 3 | Import cycles | Signature collection has no order | Modules may not import each other in a cycle |
| 40 | 4 | Recursion in a coroutine | Its frame would contain itself | The recursive call is written `box`, which shows the allocation |
| 41 | 4 | Cancelling by discarding a frame | Linear values in it are never consumed, and their cleanup may need to wait | Frames are never discarded; cancellation arrives as `fail[cancelled]`, and awaits inside `defer` are shielded |
| 42 | 4 | `break` out of a `for` over an iterator | The iterator is left paused holding resources | Every `yield` is an exit point for the checker; leaving the loop resumes the iterator on its exit path |
| 43 | 4 | Mutex held across `await` | Another task on the same thread deadlocks on it | `await` inside a mutex block is a compile error |
| 44 | 4 | A callback that suspends | A function declaring `needs { f }` must itself pause | It is instantiated twice: plain, and as a state machine |
| 45 | 4 | Ending an isolate mid-flight | Cleanup code does not run | Control jumps to the isolate’s root; the runtime frees its heap and closes the handles it opened; nothing outside could see its data |
| 46 | 4 | Messages between isolates | A value cannot belong to two heaps | A send deep-copies into the receiver’s heap |
| 47 | 4 | Stack depth without guard pages | Microcontrollers have no memory protection | Paused tasks use no stack; `check --stack` bounds non-recursive code, and recursive functions get a limit check on entry |
| 48 | 4 | Stage 0 would need the state-machine transform | It is the largest compiler component | The same source has a second lowering, one thread per task, which is all stage 0 implements |
| 49 | 4 | Hardware registers | They need raw addresses | Declared as typed registers in ffi-flagged board packages, behind the `ffi` effect |

### Rounds 5 and 6: robustness  
| # | Round | Hole | Why it breaks | Fix |
| 50 | 5 | Hash flooding | Deterministic hashing lets an attacker pick keys that collide | Each map draws a random seed; insertion-ordered iteration keeps the seed unobservable |
| 51 | 5 | An isolate with several threads traps | Its other threads still run on the heap being freed | A stop flag polled at loop back-edges and awaits; the heap is freed once every thread has parked |
| 52 | 5 | Runaway isolate | A loop is not a trap, so it never ends | The same stop flag, set by a parent deadline, turns the next poll into a trap |
| 53 | 5 | Unbounded channels | A fast producer fills memory | Every channel has a fixed capacity; a send to a full channel suspends |
| 54 | 5 | Silent deadlock | All tasks wait and the program hangs | The executor traps, listing task states, when nothing can run and no io or timer is pending |
| 55 | 5 | Trap inside a callback called from C | Jumping out would skip foreign frames | Such a trap ends the process |
| 56 | 5 | File calls block the executor | One slow disk read stalls every task | `io.fs` and terminal input suspend; on `os` they run on a small thread pool |
| 57 | 5 | Interrupt handlers | What they may share with tasks was unspecified | An `interrupt fn` may touch only atomics and `notify` a signal |
| 58 | 5 | Long `box` chains | Recursive freeing overflows the stack | Freeing is iterative, threading its worklist through the nodes being freed |
| 59 | 5 | No dynamic dispatch | Plugins and mixed collections need it | `dyn[iface]`: an owned box with a method table |
| 60 | 5 | Large messages between isolates | Megabytes copied on every send | `blob`: immutable shared bytes, counted by the runtime outside every isolate heap |
| 61 | 5 | Errors lose their origin | A failure reaching `main` does not say where it began | Each propagating `try` records its location in a fixed per-task ring |
| 62 | 5 | Contracts are exercised only by hand-written examples | Most inputs are never tried | `check --fuzz` generates arguments, filters by `requires`, and checks `ensures`, invariants and traps |
| 63 | 5 | Contract broken by constant arguments | Found only at run time | The interpreter evaluates such calls during `check`; a violation is a compile error |
| 64 | 5 | A dependency quietly gains an effect | An upgrade adds `io.net` to a parser | The lockfile records public effect sets; widening fails the build until accepted |
| 65 | 5 | Look-alike and hidden characters in source | Reviewed code differs from compiled code | Source is ASCII outside strings and comments; direction-control characters are rejected everywhere |
| 66 | 5 | Floats as keys | NaN breaks equality, hashing and sorting | Floats do not derive `eq`, `hash` or `order`; `total_order` is explicit |
| 67 | 5 | Channel dropped while holding linear items | The items are never consumed | A channel of linear items is itself linear and is emptied with `drain` |
| 68 | 5 | Interrupted from the keyboard | The process dies with cleanup skipped | A termination signal cancels the root nursery, so defers run |
| 69 | 5 | No way to store an outcome | `fail` is control flow only | `result[t, e]` is an ordinary enum; `catch` makes one and `try get(move r)` unwraps it |
| 70 | 5 | Unspecified basics | Modules, packages, primitive types, grammar and exit status were missing | Added: the modules section and the grammar sketch |
| 71 | 6 | Poll cost | A load and branch on every loop iteration | A loop whose body already calls or awaits polls there; single-isolate `core` builds omit polls |
| 72 | 6 | `blob` brings back reference counting | Counting was cut to avoid cycles and hidden mutation | Bytes hold no references and cannot change, so neither problem can occur |
| 73 | 6 | Effects of a `dyn` call | The callee is unknown at compile time | Interface methods declare their effects, and those are what the call needs |
| 74 | 6 | Fuzzing types with invariants | Random field values are mostly invalid | Values are built through the type’s public constructors; the invariant filters the rest |
| 75 | 6 | Map seeds without an entropy source | `heap` targets may have no random device | The platform or board package supplies one boot seed to the runtime |
| 76 | 6 | Cost of error traces | Recording on every call would be slow | The ring is written only while a failure propagates; sixteen entries, no allocation |
| 77 | 6 | Deadlock detection with threads | A multi-thread wait cycle is not cheaply visible | Detection is guaranteed for one thread; with `par`, debug builds report locks held past a timeout |

## Memory model  
Safety rests on one fact: a reference never outlives the construct that created it. Nothing can dangle, so there is nothing for a lifetime to describe.  

### Ownership  
- Every value has exactly one owner: a local, a field or a container slot.  
- `let` binds an immutable local and `var` a mutable one. Shadowing is not allowed.  
- Assignment and `move` transfer ownership. The source is dead afterwards, tracked by an ordinary definite-initialisation pass inside the function.  
- Types declared `copy` (scalars, handles, small plain structs) duplicate implicitly. Everything else needs an explicit `copy x`.  
- There are no partial moves. Destructure the whole value, or use `replace(mut place, new)` to take the old one out.  
- `box[t]` is an owned, never-null heap value for recursive types. A long chain is freed iteratively, never by recursion.  

### Argument modes  
The mode is written in the signature and again at every call site.  
| Mode | Call site | The callee may | The caller afterwards |
| Read | `f(x)` | Read `x` | Has `x` unchanged |
| Mutate | `f(mut x)` | Read and write `x` in place, but not consume it | Sees the changes |
| Move | `f(move x)` | Own `x` | Cannot use `x` |
Functions return by value only. No function returns a reference.  

### The freeze rule  
Four constructs create a reference: a call argument, a `with` block, a `for` loop and a closure capture. While the reference is live, the variable it came from is frozen:  
- Read reference: the variable can be read, but not mutated or moved.  
- `mut` reference: the variable cannot be touched at all.  
All four constructs are lexical, so the check is a walk over enclosing scopes. There is no inference and no annotation.  
Two details keep the rule usable. Distinct fields of one struct are disjoint, so `swap(mut p.x, mut p.y)` is fine. Arguments are evaluated to values left to right before any reference starts, so `push(mut v, len(v))` is fine too.  
Two indexes into one container are never assumed disjoint. `with mut a, mut b = v[i], v[j] { }` gives both and traps if `i == j`.  

### Scoped access and yielding functions  
A `with` block borrows one place for the length of the block. An `access fn` lets a library do the same: it runs up to a single `yield`, lends that place to the caller’s block, then finishes.  
```
access fn entry(m: mut map[string, u32], key: str, init: u32) -> mut u32
    needs { alloc }
{
    let i = find_or_insert(mut m, key, init)
    yield mut m.slots[i].value
}

with mut n = entry(mut counts, word, 0) { n += 1 }
```
An `iter fn` yields many times and drives a `for` loop. A recursive one writes `box` on the inner call, because a coroutine’s frame has a fixed size.  
```
iter fn walk(t: tree, at: handle[node]) -> node needs { alloc } {
    with n = t.nodes[at] {
        yield n
        for c in n.children { for d in box walk(t, c) { yield d } }
    }
}
```
Both are coroutines, lowered by the same transform as suspending tasks. The block stays in the calling function, so `return`, `break` and `try` inside it are ordinary. Leaving a `for` loop early resumes the iterator on its exit path, so its defers run.  
An iterator can also be bound and stepped by hand: `iter it = words(src)`, then `next(mut it)`. The binding cannot be moved, stored or returned. This is how two sequences are walked in step.  
A plain `access fn` must yield exactly once on every path that does not fail. One declared `-> mut v?` may return without yielding, which selects the caller’s `else` branch.  

### Views  
`str` and `slice[t]` are references to part of a `string`, `vec` or `buf`. They can be parameters and block bindings, never fields or return values. A struct that needs to remember a piece of text stores a `span { start, len }` and indexes the source when it needs the bytes.  

### Pools and handles  
Shared and cyclic structures live in a `pool[t]` and point at each other with `handle[t]`, a `copy` value holding a 32-bit index and a 32-bit generation.  
```
var nodes = pool.new[node]()
let a = insert(mut nodes, node{ name: "a", visits: 0 })

nodes[a].visits += 1                 // traps if `a` is stale
with mut n = nodes[a] {              // `nodes` is frozen inside the block
    n.visits += 1
} else {
    // runs instead of trapping when `a` is stale
}
remove(mut nodes, a)                 // bumps the slot's generation
```
A slot whose generation reaches its maximum is retired and never reused. Debug and test builds also check that a handle is used with the pool that issued it.  

### What traps  
A trap is a detected bug. These trap: an index out of bounds, integer overflow, division by zero, a stale handle without an `else`, a lossy checked conversion, a failed contract, and overlapping places in a multi-place `with`.  

## Types and generics  
The type system is deliberately small: structs, tagged enums, generics with interface bounds, and nothing that resolves differently depending on context.  

### Data types  
- Primitives: `bool`, `unit`, `i8` to `i64`, `u8` to `u64`, `usize` for indexes and lengths, `f32` and `f64`.  
- Structs and tagged enums, with exhaustive `match`. There is no null; absence is `option[t]`.  
- `result[t, e]` is an ordinary enum for storing an outcome. `f() catch` produces one and `try get(move r)` turns it back into control flow.  
- `array[t, n]` is a fixed-size inline array. Its size is the only non-type generic parameter, and it needs no heap.  
- Fields are private to the defining module unless marked `pub`. This is what lets a type’s invariant hold.  
- Equality, hashing, ordering and printing come from an explicit `derives eq, hash, order, show` on the type. Nothing is derived silently.  
- Integers trap on overflow. Wrapping arithmetic is spelled `+%`, `-%`, `*%`.  
- Floating point is strict IEEE with no fused operations, so every backend gives the same bits. Floats cannot derive `eq`, `hash` or `order`; code that needs an ordering calls `total_order`.  
- There are no implicit conversions. `i64(x)` is a checked conversion that traps on loss; `trunc[u8](x)` discards bits on purpose.  
- `string` is owned UTF-8 text and `str` is a view of it. A string literal is a `string` with a static flag, so it owns nothing and costs no allocation. Slicing a `str` in the middle of a character traps.  
- Passing an owned `string` where a `str` is expected is a read borrow, not a conversion.  
- `blob` is immutable shared bytes, counted by the runtime. It is the one shared-ownership type, and it is safe because bytes hold no references and never change.  

### Functions and lookup  
There is no overloading. A call `push(mut v, x)` looks up `push` in the namespace of its first argument’s type, then in the current module. Only the module that defines a type may add functions to its namespace, so one name and one first-argument type select exactly one function.  
There are no methods, default arguments or variadics. String interpolation, `"{word}: {n}"`, is built in and needs `alloc`.  
Every result other than unit must be used or discarded on purpose with `_ = f()`.  

### Generics and interfaces  
- A generic body is checked once against its declared bounds, never per instantiation. Errors point at the definition or the call, not inside expanded code.  
- Bounds are interfaces: `fn sort[t: ordered](v: mut vec[t])`.  
- Code generation monomorphises. Identical instantiations are shared and cached by definition hash plus type arguments.  
- Dispatch is static by default. The cheapest stored dynamic behaviour is an enum plus `match`, or a plain function pointer.  
An interface is implemented for a type at most once, in the module that defines the type or the interface. Modules may not import each other in a cycle.  
When the set of implementations is open, `dyn[shape]` holds any value whose type implements `shape`: an owned box plus a method table. It needs `alloc` to create, it owns its value like any other box, and a call through it needs exactly the effects the interface method declares. Interfaces with generic methods cannot be used as `dyn`.  

### Closures  
A closure can be passed down to a call but never stored or returned. Because it cannot outlive its scope, it may capture by reference under the freeze rule.  
Captures that are mutated or moved must be listed: `fn[mut total](x: u32) { total += x }`. A non-capturing function is a plain value of type `fn(t) -> u needs { ... }` and can be stored anywhere.  

### Linear types  
A type declared `linear` must be consumed on every path out of the scope that owns it. Files, sockets and transactions are linear. Plain memory is not.  
- A struct or enum holding a linear value is itself linear.  
- Assigning over a linear place is a compile error. `replace` hands the old value back.  
- A type parameter is assumed non-linear. A function that declares `[t: any]` accepts linear types and may not implicitly drop or copy a `t`.  
- A container of linear values is emptied with `drain(move c, fn(move item) { ... })`.  

## Effects  
An effect is a permission, and the set is closed: twelve built-in names, declared on every named function, checked by set inclusion and erased before code generation.  
| Effect | A function needs it to |
| `alloc` | Allocate heap memory |
| `fail[e]` | Return early with an error of type `e` |
| `suspend` | Pause at an `await`: wait on the network, a timer, a channel or another task |
| `par` | Run tasks on other threads, or touch a mutex or atomic |
| `io.fs` | Read or write files |
| `io.net` | Use sockets |
| `io.clock` | Read the time or set timers |
| `io.rand` | Draw system randomness |
| `io.env` | Read arguments and environment variables |
| `io.term` | Use standard input, output and error |
| `io.proc` | Start or signal other processes |
| `ffi` | Call a function from an ffi package |
`io` alone means every `io.*` effect.  

### Rules  
- Every named function writes `needs { ... }`. An empty set is written `needs {}`.  
- The effects of a body must be a subset of what the function declares. That is the whole check.  
- A function that calls a parameter names it in its set: `fn each[t](v: vec[t], f: fn(t)) needs { f }`. The call then has whatever effects the argument has.  
- Function-pointer types and interface methods carry effect sets. An implementation may declare less than its interface, never more.  
- `main` is the only place the full set starts. Nothing can acquire an effect its callers did not pass down.  
- Contract expressions must have an empty effect set.  

### What an effect-free function guarantees  
A function with no `io`, no `par` and no `ffi` returns the same result, or the same trap, for the same arguments. Three choices make that true: maps iterate in insertion order (which also hides each map’s random hash seed), no address is ever observable, and there is no global mutable state.  
This is what makes caching, fuzzing and `#expect` sound.  

### Two exceptions, both explicit  
- `dbg(x)` prints to standard error and needs no effect. `check --release` rejects any `dbg` that remains.  
- Running out of memory traps. `alloc` says a function may allocate, not that allocation can fail gracefully.  

### Audit  
`effects <package>` lists the effect set of every public function. A dependency cannot open a socket or read a file without that showing in its signatures and in this report.  
The lockfile records the public effect sets of every dependency. An upgrade that widens one, such as a parser that starts needing `io.net`, fails the build until someone accepts the change.  

### Profiles  
A target profile is nothing more than the effect set `main` may declare. Library code carries no profile marker; its signatures already say where it can run.  
| Profile | Effects allowed | What the runtime provides |
| `core` | `fail`, `suspend`, `ffi`, and `par` for atomics only | No heap and no operating system: arrays, fixed-size nurseries and channels, a single-threaded executor, interrupt signals, a board trap hook |
| `heap` | `core` plus `alloc` | An allocator, so `vec`, `map`, `pool`, `string`, `box`, `dyn`, `blob` and isolates |
| `os` | Everything | Threads, mutexes, files, sockets, terminal, clock, randomness, processes |
This is why `alloc` is an effect. A function without it runs on a microcontroller, inside a fixed nursery and under a hard memory budget, and the compiler can prove that from the signature.  
Containers also offer fallible forms such as `try_push`, which return `fail[out_of_memory]` and let code on small heaps handle exhaustion without a trap.  

## Errors, traps and cleanup  
There are two kinds of failure and they never mix: `fail` is an expected outcome the caller must handle, and a trap is a bug that ends the isolate it happened in.  

### Expected failure  
- A function that can fail declares `fail[e]`, where `e` is an error type or a union such as `fs_err | parse_err`.  
- Every call to it is marked. `try f()` passes the error to the caller; `f() catch e { ... }` handles it here.  
- An unmarked call to a failing function is a compile error, so every early exit is visible in the source.  
- Error unions widen automatically at `try`. There are no exceptions and no unwinding.  
Every error carries a return trace. Each `try` that passes a failure upward writes its source location into a sixteen-entry ring owned by the task. Nothing is written on the success path and nothing is allocated. An unhandled failure prints the trace, so the report shows where the error began, not only where it surfaced.  
`main` may declare `fail[e]`. A failure that reaches it prints the error and its trace and exits with a non-zero status.  

### Cleanup  
Plain memory is freed when its owner leaves scope, in reverse order of declaration. This is the one implicit action in the language, and it has no effects and cannot fail.  
Linear values are never cleaned up implicitly. The checker requires each one to be consumed on every exit path, and two statements make that practical:  
- `defer stmt` runs on every exit from the scope.  
- `errdefer stmt` runs only on exits caused by `fail`.  
A value named in a `defer` stays usable by read and `mut` until the scope ends, but can no longer be moved elsewhere. An `errdefer` is skipped on any path where its value has already been moved.  
```
fn save(path: str, data: slice[u8])
    needs { io.fs, alloc, fail[fs_err] }
{
    var tmp = try fs.create_temp(path)   // tmp: linear
    errdefer fs.discard(move tmp)        // failure exits delete the temp file
    try fs.write(mut tmp, data)
    try fs.persist(move tmp, path)       // success consumes tmp
}
```
Deferred statements are expanded statically at each exit point. There are no runtime flags and no hidden cleanup tables. A deferred statement may not propagate `fail`; it must handle its own errors.  

### Traps  
A trap records the failed check, the source location, a stack trace and the current state of every task, then ends the isolate it happened in. Defers do not run. The runtime frees the isolate’s heap in one step and closes every handle the isolate opened.  
No code inside the isolate ever observes the trap, which keeps traps from becoming a second, hidden error channel. Only the parent sees it, as `fail[trapped]` carrying the record. A trap in the root isolate ends the process, or calls the board’s trap hook on the `core` profile.  

## Concurrency  
Concurrency is stackless tasks inside nurseries. A function that can pause declares `suspend`, every pause is written `await`, and each task compiles to a state machine whose size is known at compile time.  
```
fn fetch(c: mut conn, path: str) -> string
    needs { suspend, io.net, alloc, fail[net_err] }
{
    try await send(mut c, path)
    try await read_all(mut c)
}

fn fetch_both(a: mut conn, b: mut conn, left: mut string, right: mut string)
    needs { suspend, io.net, alloc, fail[net_err] }
{
    try nursery n {
        spawn(n, fn[mut a, mut left]  { left  = try await fetch(mut a, "/left") })
        spawn(n, fn[mut b, mut right] { right = try await fetch(mut b, "/right") })
    }
}
```

### Tasks and frames  
- `suspend` is an effect like any other. A call to a suspending function is written `await f()`, or `try await f()` if it can also fail.  
- A suspending function compiles to a state machine with one state per `await`. Locals that live across an `await` become fields of its frame.  
- A frame is second-class. It exists only inside an `await` expression or a nursery slot, and it can never be moved, stored or returned. This is what lets a paused task keep references without breaking the memory model.  
- A callee’s frame is embedded in its caller’s frame, so `await` allocates nothing. A recursive suspending call is written `await box f()`, which shows the allocation.  
- Everything that waits suspends: sockets, files, terminal input, timers, channels and joins. On the `os` profile, file calls run on a small thread pool so a slow disk never stalls other tasks.  
- Terminal output is buffered and does not suspend. It is flushed at exit and by `await term.flush()`.  

### Nurseries  
- A `nursery` block owns the frames of the tasks spawned into it and does not end until all of them finish.  
- `nursery n` grows on the heap and needs `alloc`. `nursery[4] n` has four fixed slots and needs none.  
- Task closures capture under the freeze rule: any number of tasks may read a variable, or exactly one may hold it `mut`.  
- If a task fails, its siblings are cancelled and the nursery itself fails, so the block is marked `try`.  
- There are no task handles. Results go into captured variables or through channels.  

### Explicit state  
The state machine is not hidden. `check --frames` lists, for every suspending function, each state with the source line of its `await` and the frame size in bytes. A trap record and the debugger show every task as `pending at <state>`, `done` or `failed`.  

### Threads  
Tasks spawned with `spawn` share one thread and switch only at an `await`, in a fixed order, so a run is reproducible. `spawn_par` puts a task on another thread and needs `par`. The capture rules are the same for both.  

### Sync types  
Three runtime types can be mutated through a read reference; they are the only interior mutability in the language.  
| Type | Use | Needs |
| `channel[t]` | Send and receive moved values between tasks | `suspend` |
| `mutex[t]` | Shared state between threads, through `with mut g = lock(m) { }` | `par` |
| `atomic[t]` | Lock-free counters and flags | `par` |
An `await` inside a mutex block is a compile error. Locking a mutex the current task already holds traps.  
Every channel is created with a fixed capacity, `channel.new[t](16)`, and a send to a full channel suspends. Back-pressure is therefore the default and no queue grows without bound. A channel whose items are linear is itself linear and is emptied with `drain`.  

### Cancellation  
`cancel(n)` marks a nursery as cancelled. Each of its tasks then gets `fail[cancelled]` from the `await` it is paused at, and cleans up through its ordinary `try`, `defer` and `errdefer` paths. Awaits inside a `defer` or `errdefer` are shielded from cancellation.  
A frame is never discarded part-way. Every task runs to its end, so every linear value reaches its cleanup. Timeouts are built from `cancel` and a timer.  
`try timeout(ms(500)) { ... }` is the common form: a nursery with a timer that cancels it. A termination signal from the operating system cancels the root nursery, so an interrupted program still runs its defers.  

### Isolates  
An isolate is the unit a trap destroys. It has its own heap and shares no memory with the rest of the program.  
```
let w = isolate.start(handle_request, move req, mb(64))   // w: linear
let reply = await isolate.join(move w) catch t { error_page(t) }
```
- An isolate starts from a non-capturing function plus moved or copied arguments. No reference crosses the boundary.  
- Its heap has an optional byte limit. Exceeding the limit is a trap in that isolate only.  
- Isolates talk through channels. A message is deep-copied into the receiver’s heap, except a `blob`, which is shared.  
- On a trap, control jumps to the isolate’s root. Its heap is freed whole, its handles are closed, and `join` returns `fail[trapped]` with the trap record.  
- Every isolate has a stop flag, polled at loop back-edges and at every `await`. A trap sets it so the isolate’s other threads park before the heap is freed. A parent deadline sets it to end an isolate that loops forever.  
- This is safe because nothing outside the isolate could see a half-updated value. The rule against shared mutable state is what pays for it.  
- Linear guarantees hold inside an isolate that does not trap. When one traps, the runtime closes its handles, but an obligation such as a commit is simply not met.  

### Interrupts  
On the `core` profile an `interrupt fn` is bound to a hardware vector by the board package. It may read and write atomics and call `notify` on a signal, and nothing else: no `alloc`, no `suspend`, no `fail`. A task waits for the event with `await wait(sig)`, so all real work happens in ordinary tasks under the ordinary rules.  

### What is and is not guaranteed  
Data races are impossible. Deadlock is possible but not silent: when no task on a thread can run and no io or timer is pending, the executor traps and lists every task’s state. With several threads a wait cycle is harder to see, so debug builds report any lock held past a timeout.  
A function without `par` cannot observe thread scheduling, and under the simulated runtime a test run with tasks replays exactly.  

## Contracts and the check loop  
Every function can carry its own specification and its own examples, and one command checks all of it in a form a program can read. This is the part of the design aimed at agents.  

### Contracts  
```
type account = { pub id: u64, balance: i64 }
    invariant balance >= 0

pub fn withdraw(a: mut account, amount: i64) needs {}
    requires amount > 0 and amount <= a.balance
    ensures  a.balance == old(a.balance) - amount
{
    a.balance -= amount
}
```
- `requires` is checked on entry and `ensures` on normal exit. `result` names the return value; `old(x)` is the entry value and is allowed only for `copy` types.  
- A type `invariant` is checked when a public function of the defining module constructs the type or finishes with `mut` access to it. It may mention only private fields, so outside code cannot break it.  
- `assert` checks a condition mid-body.  
- Contract expressions must be effect-free, so adding or removing one cannot change what a correct program does.  
- Contracts are checked in every build. Stripping them takes an explicit build flag, which is recorded in the binary.  

### Examples as tests  
```
#expect clamp(5, 0, 3) == 3
#expect clamp(-1, 0, 3) == 0
#expect_trap clamp(1, 3, 0)
fn clamp(x: i64, lo: i64, hi: i64) -> i64 needs {}
    requires lo <= hi
    ensures  lo <= result and result <= hi
{
    if x < lo { lo } else if x > hi { hi } else { x }
}
```
- `#expect` and `#expect_trap` sit above a function and apply to functions with no `io`, `par` or `ffi`. Arguments are literals or constructor expressions.  
- Anything stateful goes in a `test "name" { ... }` block in the same file.  
- `test_error E0312 { ... }` holds code that must fail to compile with that error code.  
- Tests that need `io` run against the simulated runtime: a virtual clock, seeded randomness, in-memory files and a loopback network. A failing run replays exactly.  

### Generated tests  
A contract is also a test oracle, so the compiler can test a function nobody wrote examples for. `check --fuzz` takes every function with no `io`, `par` or `ffi` and:  
- Generates arguments from the parameter types. Values of a type with an invariant are built through its public constructors.  
- Discards argument sets that fail `requires`.  
- Runs the function in the interpreter and reports any failed `ensures`, broken invariant or trap.  
- Shrinks a failing input to a small one and prints it as a ready-to-paste `#expect` line, with the seed that reproduces it.  
One cheaper check runs on every `check`: a call whose arguments are all constants is evaluated, so `clamp(1, 3, 0)` in ordinary code is a compile error, not a trap.  

### The `check` command  
`check --json` does four things, in order, and stops at the first that fails:  
- Parses and type-checks every changed function, including modes, the freeze rule, linear exits and effects.  
- Runs the `#expect` lines and tests of changed definitions and of everything that depends on them, in the IR interpreter.  
- Reports the number of contracts, expects and tests added and removed since the last accepted run.  
- Prints one record per root cause, with no cascades.  
```
{"code":"E0312","file":"bank.src","span":[41,9,41,14],
 "message":"`acct` is frozen by the `with` at 39:5",
 "fix":{"replace":[41,9,41,14],"with":"a"}}
```

### Other loop tools  
- A typed hole, `?`, compiles to an error that states the expected type and lists in-scope values that fit.  
- `check --fix` applies mechanical fixes: missing `needs` entries, missing `try`, missing `mut` at a call site.  
- `fmt` has one canonical output, so diffs contain only real changes.  
- `explain E0312` prints the rule, a failing example and a passing one.  
- Error codes are stable across compiler versions.  
Two reports cover what would otherwise be hidden in generated code. `check --frames` prints the states and frame size of every suspending function. `check --stack` prints the worst-case stack depth of non-recursive code.  

## FFI and the trusted base  
The language has no unsafe construct, so unsafety is a property of whole components, not of lines of code. The guarantee is: a program built only from language source cannot read freed, uninitialised or out-of-bounds memory, and cannot race, unless a trusted component has a bug.  
| Trusted component | What it contains | How it stays small |
| Runtime | `buf[t]`, the allocator and isolate heaps, the task executor, threads and the three sync types, system calls for `io`, the trap handler | `vec`, `map`, `pool`, `string` and `box` are written in the language on top of `buf[t]`; the `core` profile drops everything but the executor and trap hook |
| Backend | The C compiler in stages 0 and 1, the native backend in stage 2 | Emitted C avoids undefined behaviour by construction |
| FFI packages | Bindings to C libraries and board packages for hardware registers | Marked in the package manifest and listed by the build |

### `buf[t]`  
`buf[t]` is the one primitive that touches raw memory: a fixed-capacity heap array that tracks how many slots are initialised. It offers bounds-checked indexing, `push` that traps when full, `pop` and `swap`. Uninitialised slots cannot be read because nothing addresses them.  
A `vec` is a `buf` plus a grow step that allocates a larger `buf` and moves the elements across. A `pool` is a `buf` of `{ gen, option[t] }` slots.  

### FFI packages  
- Only a package with `ffi = true` in its manifest may contain `extern "c"` declarations.  
- The root application lists the ffi packages it accepts. The build fails on any other.  
- Extern signatures use C scalars, `buf[u8]` passed as pointer plus length, and `cptr`, an opaque value the language cannot dereference or do arithmetic on.  
- Every extern function needs `ffi` plus whatever effects it claims. The claim is not verified.  
- A binding package should wrap raw `cptr` values in linear types so that the rest of the program gets checked cleanup.  
Even inside an ffi package, language code cannot corrupt memory by itself. It can only call C that does.  
Hardware registers follow the same route. A board package declares each one as a typed `register[t]` at a fixed address, and reading or writing it needs `ffi`. Application code never holds an address.  
C may call back into the language only through a non-capturing function declared `extern`. A trap inside such a callback ends the process, because leaving an isolate would mean jumping over foreign stack frames.  

### Backend obligations  
- Overflow, shift and division checks are emitted before the operation, so the C never executes an undefined one.  
- Evaluation order is fixed left to right through temporaries.  
- Output is compiled with `-fno-strict-aliasing` and `-ffp-contract=off`.  
- With an operating system, every thread stack has a guard page and frames are probed, so stack exhaustion is a trap.  
- Without one, recursive functions check a stack limit on entry, and `check --stack` gives a static bound for the rest. Paused tasks use no stack at all.  
- No uninitialised C variable is ever read: the checker’s definite-initialisation pass covers it.  
- A trap leaves an isolate with a jump to its root frame. Nothing between needs to run, because memory and handles are reclaimed by the runtime.  

## Modules, packages and builds  
A file is a module, a directory with a manifest is a package, and neither has any behaviour of its own: importing a module runs no code.  
- `import net.http` brings a module's public items into scope under its last name, `http`.  
- Items are private to their module unless marked `pub`. Modules may not import each other in a cycle.  
- Constants are literals and aggregates of literals. There is no code that runs before `main`.  
- Source is ASCII outside string literals and comments, and direction-control characters are rejected everywhere.  
- The manifest names the package, its version, its dependencies, its target profile, whether it is an ffi package, and which ffi packages it accepts.  
- The lockfile pins every dependency by content hash and records its public effect sets.  
- A build is a pure function of the source, the lockfile and the target. The same inputs give the same bytes.  

### Standard library by profile  
| Profile | Modules |
| `core` | `option`, `result`, `array`, `slice`, `str`, `span`, `atomic`, `signal`, fixed `nursery` and `channel` |
| `heap` | `vec`, `map`, `pool`, `string`, `box`, `dyn`, `blob`, `isolate` |
| `os` | `fs`, `net`, `term`, `clock`, `rand`, `env`, `proc`, `mutex`, threads |

## Grammar sketch  
The whole surface fits on one page and is meant for a hand-written recursive-descent parser, with precedence climbing for expressions. One rule removes the usual ambiguity: a struct literal may not appear bare in the condition of `if`, `while`, `for`, `with` or `match`; it must be parenthesised there.  
```
file       = { import | item }
import     = "import" name { "." name }
item       = [ "pub" ] ( type_def | fn_def | const_def | iface_def | impl_def )
           | test

type_def   = "type" name [ generics ] "=" [ "linear" | "copy" ] ( struct | enum )
             [ "derives" name { "," name } ] { "invariant" expr }
struct     = "{" [ field { "," field } ] "}"
field      = [ "pub" ] name ":" type
enum       = variant { "|" variant }
variant    = name [ "(" type { "," type } ")" ]
generics   = "[" gparam { "," gparam } "]"
gparam     = name [ ":" ( name | "any" ) ]

fn_def     = { attr } [ "access" | "iter" | "interrupt" | "extern" ] "fn" name
             [ generics ] "(" [ param { "," param } ] ")" [ "->" ret ]
             needs { contract } block
param      = [ "mut" | "move" ] name ":" type
ret        = [ "mut" ] type [ "?" ]
needs      = "needs" "{" [ effect { "," effect } ] "}"
effect     = "alloc" | "suspend" | "par" | "ffi" | "io" [ "." name ]
           | "fail" "[" type { "|" type } "]"
           | name                              (* a function parameter *)
contract   = ( "requires" | "ensures" ) expr
attr       = ( "#expect" | "#expect_trap" ) expr
test       = "test" string block | "test_error" code block

block      = "{" { stmt } [ expr ] "}"
stmt       = ( "let" | "var" ) name [ ":" type ] "=" expr
           | "iter" name "=" expr
           | place assign_op expr
           | "_" "=" expr
           | ( "defer" | "errdefer" ) stmt
           | "return" [ expr ] | "break" | "continue"
           | "yield" [ "mut" ] expr
           | "assert" expr
           | "for" name [ "," name ] "in" expr block
           | "while" expr block
           | "with" bind { "," bind } "=" expr { "," expr } block [ "else" block ]
           | [ "try" ] "nursery" [ "[" int "]" ] name block
           | expr
bind       = [ "mut" ] name

expr       = [ "try" ] [ "await" ] [ "box" ] binary [ "catch" name block ]
binary     = unary { binop unary }
unary      = [ "-" | "not" ] postfix
postfix    = primary { "." name | "[" expr "]" | "(" [ arg { "," arg } ] ")" }
arg        = [ "mut" | "move" | "copy" ] expr
primary    = literal | name | "?" | "(" expr ")" | block
           | "if" expr block [ "else" ( block | if ) ]
           | "match" expr "{" { pattern "=>" expr "," } "}"
           | name "{" [ name ":" expr { "," name ":" expr } ] "}"
           | "fn" [ "[" capture { "," capture } "]" ] [ "(" [ param { "," param } ] ")" ] block
capture    = [ "mut" | "move" ] name
```

## Syntax tour  
One small program shows most of the language: a word counter with a pure core and a thin `io` shell.  
```
// wc: count how often each word appears in a file.

#expect is_letter('a') == true
#expect is_letter(' ') == false
fn is_letter(b: u8) -> bool needs {} {
    (b >= 'a' and b <= 'z') or (b >= 'A' and b <= 'Z')
}

// Pure core: text in, counts out.
#expect len(tally("a b a")) == 2
#expect len(tally("")) == 0
fn tally(src: str) -> map[string, u32] needs { alloc }
    ensures len(result) <= len(src)
{
    var counts = map.new[string, u32]()
    for w in words(src, is_letter) {          // w: str, a view into src
        with mut n = entry(mut counts, w, 0) { n += 1 }
    }
    counts
}

fn load(path: str) -> string
    needs { suspend, io.fs, alloc, fail[fs_err] }
{
    var f = try await fs.open(path)           // f: linear
    defer fs.close(move f)
    try await fs.read_all(mut f)
}

pub fn main(args: vec[string]) needs { suspend, io.fs, io.term, alloc } {
    if len(args) < 2 {
        term.print("usage: wc <file>")
        return
    }
    let src = await load(args[1]) catch e {
        term.print("cannot read {args[1]}: {fs.describe(e)}")
        return
    }
    let counts = tally(src)
    for word, n in counts {
        term.print("{word}: {n}")
    }
}
```
What to notice:  
- `tally` declares only `alloc`, so it cannot read a file or the clock. Its `#expect` lines are sound, and `check --fuzz` can test it against its `ensures` with generated text.  
- `words` is an `iter fn` and `entry` is an `access fn`. Neither returns a reference; both lend one to the block.  
- While the `for` loop runs, `src` is frozen for writing. While the `with` block runs, `counts` cannot be touched except through `n`.  
- `f` is linear. Removing the `defer` line is a compile error, because the `try` on the next line is an exit path that would leak it.  
- The two `await`s in `load` are its two states. Built as a command-line tool, the thread lowering turns each into a plain blocking call.  
- `main` handles the failure with `catch`, so it does not declare `fail`. Its signature shows every way the program touches the outside world.  
- `counts` iterates in insertion order, so the output is the same on every run even though each map hashes with its own seed.  

## Compiler  
The compiler is a pipeline in which every function body is an independent unit of work. It starts by emitting C from a host-language implementation and ends self-hosted with its own native backend.  

### Pipeline  
- **Parse.** A hand-written lexer and recursive-descent parser turn each file into a flat syntax tree: arrays of nodes addressed by index, no pointers.  
- **Collect signatures.** Types, function signatures with modes, effects and contracts, and interfaces are gathered per module, in import order.  
- **Check bodies.** Each function is checked alone and in parallel: types, modes and the freeze rule, initialisation and moves, linear exit paths including every `await` and `yield`, effect inclusion, contract purity.  
- **Lower.** Checked functions become a mid-level IR in which drops, defers, bounds checks, contract checks and suspension points are all explicit instructions.  
- **Interpret.** `check` runs `#expect` lines and tests directly on the IR. The interpreter gives each task its own frame stack and schedules them in a fixed order against the simulated runtime.  
- **Lower suspension.** `build` turns `await` and `yield` into one of two forms: state machines, or one thread per task with blocking calls. Both are sound because the freeze rule never relies on where a task may be interrupted.  
- **Generate.** The result is monomorphised and emitted as C11, with `#line` directives so debuggers show the original source.  

### Why it is fast  
- A body depends only on its own text and the signatures it names. Every named function declares its full signature, so nothing is inferred across functions.  
- The cache key for a checked body is a hash of that text and those signatures. An edit to one body rechecks one body.  
- There are no macros, no compile-time execution and no overload resolution.  
- Generic bodies are checked once, not per instantiation.  
- The slow step, the C compiler, runs only for `build`, never for `check`.  

### Bootstrap  
- **Stage 0.** Written in Rust or Zig, emitting C. It implements only what the compiler’s own source needs, in this order: types, modes and moves; the freeze rule with `with` and built-in `for`; `fail`, `try`, `defer` and linear types; effects; contracts, `#expect` and the interpreter; generics and interfaces. It inlines non-recursive `iter` and `access` functions, lowers tasks to threads, and aborts on a trap.  
- **Stage 1.** The compiler rewritten in the language and built by stage 0. It then builds itself, and the two outputs must match byte for byte.  
- **Seed.** The C emitted for stage 1 is checked in, so a C compiler alone can rebuild the toolchain. Stage 0 is retired.  
- **Stage 2.** Written once, in the language: the state-machine lowering, isolates, and the `core` and `heap` profiles.  
- **Stage 3.** A native x86-64 and arm64 backend for instant development builds. C stays as the optimising and porting backend, which is also what reaches microcontrollers.  
Stage 1 is the real acceptance test. A compiler is trees, graphs and string slices, which is exactly where spans, pools and handles replace stored references.  

### Checker rules and error codes  
Every rule in this spec maps to one family of stable error codes, and each family is one pass over a function body.  
| Codes | Family | Typical error |
| E01xx | Types and lookup | No function `push` for this first argument |
| E02xx | Modes, moves and initialisation | Value used after `move`; missing `mut` at the call site |
| E03xx | Freeze rule | Variable touched while a `with`, `for`, argument or capture holds it |
| E04xx | Linear values and exits | A `try`, `yield` or `await` exit leaves a linear value unconsumed |
| E05xx | Effects and profiles | Body needs `io.net`, signature does not; `alloc` on a `core` target |
| E06xx | Contracts and tests | Contract expression has an effect; constant call violates `requires` |
| E07xx | Tasks, frames and isolates | Recursive suspending call without `box`; `await` inside a mutex block; capture crossing an isolate |
| E08xx | Packages and ffi | Import cycle; unlisted ffi package; dependency effect set widened |

### Keeping the compiler honest  
The safety claim is only as good as the checker, so the checker is tested as an adversary would test it.  
- Every test runs three ways: in the interpreter, through the thread lowering and through the state-machine lowering. All three must agree.  
- The emitted C for the whole test corpus is also built with address, undefined-behaviour and thread sanitizers. Any report from a program the checker accepted is a soundness bug in the checker.  
- A generator of random well-typed programs feeds both checks continuously.  
- The compiler builds itself to a byte-identical fixed point on every change.  

### Programs to write on paper first  
Six programs should be written in the syntax before the checker exists, because each stresses one rule:  
| Program | Rule under stress |
| Tokenizer and parser | Spans in place of stored views; flat trees |
| Hash map on `buf[t]` | Containers with no unsafe code; `access fn` |
| Network client that fails mid-request | Linear values with `try`, `defer` and `errdefer` |
| Graph editor on a pool | Handles, stale access, multi-place `with` |
| Echo server with a timeout and one isolate per connection | `suspend`, nurseries, cancellation, frame sizes, trap recovery |
| Blinking LED with a button on the `core` profile | No `alloc`, a fixed nursery, typed registers |

## Cuts, costs and open questions  
The design is lean because of what it refuses, and five questions are still open. The first is about soundness and should be settled before the safety claim is relied on; the rest are about speed and tooling.  

### Cut  
- Stored and returned references, views inside structs, and with them lifetimes.  
- Global mutable state and code that runs before `main`.  
- Task values that can be moved or stored, and task handles.  
- `rc`, `weak` and any general interior mutability. `blob` is the single, immutable exception.  
- User-defined effects, effect handlers and effect aliases.  
- Overloading, methods, default arguments, variadics, macros and compile-time execution.  
- Stored closures. `dyn` covers stored behaviour.  
- Exceptions and unwinding.  
- Unbounded channels.  
- Arenas and custom allocators.  

### Costs accepted  
- **Restructured code.** Programs keep spans and handles where other languages keep slices and pointers.  
- **Runtime checks.** Bounds, overflow, handle generations, contracts and stop-flag polls all cost cycles, and a stale handle is found at run time.  
- **Coloured functions.** A function that pauses says `suspend`, and its callers say `await`. That is the price of tasks with no hidden stack and a known size.  
- **Copied messages.** Data crossing an isolate boundary is copied unless it is a `blob`, so isolates suit request-sized work, not shared large state.  
- **Verbosity.** Every function writes `needs`, every failing call writes `try`, every call site repeats `mut` and `move`. `check --fix` writes most of it.  
- **No unsafe escape.** An algorithm that needs raw memory tricks must live in an ffi package or wait for a new runtime primitive.  

### Open questions  
| Question | Current position | Decide when |
| Is the freeze rule sound with coroutines? | Argued, not proved. The sanitizer and random-program tests are the evidence so far. | A small formal model before stage 2 ships |
| Are arenas needed for speed? | Cut. An isolate heap already frees in one step; a value escaping a finer arena is the hole to close first. | When profiling stage 1 |
| Is monomorphised C too slow to compile? | Unknown. Instantiations are shared and cached, and `check` never invokes the C compiler. | When stage 1 builds itself |
| How large do task frames get? | Unknown. Embedding callee frames is allocation-free but can waste space on rarely taken paths. | When the echo server is measured with `check --frames` |
| How are packages published and versioned? | Content-hashed lockfile only. No registry, no version solving. | After stage 1, when there is a second package |
