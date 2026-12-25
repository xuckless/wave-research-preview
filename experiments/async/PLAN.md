# Plan for 0.3: tasks

Marks used below: **[proved]** in `proofs/`, **[measured]** or **[tested]** here on one Mac (`checks.out`, `cost.out`), **[read]** in the code of Wave or libratev, **[opinion]** neither. Everything about Linux, Windows and the size of real frames is unknown until built.

`run.sh DIR` fetches libratev at `b36fa283b685434e8bd031f28dda1a233e72255d` (ABI 3.2) into DIR and runs the prototypes: `echo` (a server on libratev), `bugs` (planted bugs are found), `agree` (both lowerings, one trace), `cost`, `cheap`.

## 1. What 0.3 holds, and the order

The spec's table: nurseries, `spawn`, cancellation, deadlines, channels, `par for`, atomics, signals, `net`, `clock`, `rand`, `env`, `proc`, the simulated runtime for tests. The proof is an HTTP server and a file search on every core. It ships when both lowerings and the interpreter agree and the thread sanitizer is silent.

**Not** in 0.3: isolates, `mutex`, `irq`, `core`, `nursery[4]`, `await spawn`, fixed channels (0.5). So `examples/echo.wave` has lost its isolate until then.

| # | Step | Adds | Files | Tested by | Size |
|---|---|---|---|---|---|
| 0 | Settle the spec | The decisions in section 7 | `SPEC.md`, examples | Both parsers | small |
| 1 | Check tasks | Types, holds, captures and exits of `nursery`, `spawn`, `within`; frame rule for loops over a recursive `iter fn` | `check.rs`, `flow.rs`, `scope.rs`, `types.rs`, `explain.rs`, `hir.rs`, `tools/holes.py` | A `reject/` file for each rule, mutants, random programs | large |
| 2 | Interpret tasks | One baton per task, virtual clock, ordered queue, `clock.sleep`, channels, signals. **This is the reference** | `interp.rs`, `interp/`, `std.wave` | `tests/run`, replays from a seed | large |
| 3 | Compile, a thread per task | The runtime's scopes, queue and timers in C; a cancelled exit at each `await` | `emit.rs`, `emit/`, `runtime.h` | Same output as step 2, all sanitizers, `fuzz.py` with tasks | medium |
| 4 | Compile, state machines | Frames | `emit.rs`, `emit/expr.rs`, `emit/frames.rs` | Three-way `fuzz.py`; frame sizes in `facts` | large |
| 5 | Real io | libratev, helper threads, `net`, real `clock`, waiting externs, files that pause | `runtime.h`, `emit/library.rs`, `std.wave`, the build | Echo server, its cancel tests | medium |
| 6 | Loopback for tests | `net` in memory on the simulated runtime | `interp/library.rs`, `runtime.h` | The server's own `test` blocks; then the HTTP server | medium |
| 7 | Every core | Atomics, `par for`, a pool of workers | `check.rs`, `emit/`, `runtime.h`, `interp.rs` | Thread sanitizer, switches at each atomic; then the file search | large |
| 8 | The rest | `rand`, `env`, `proc` | `std.wave`, both libraries | `run/` files | small, `proc` medium |

Steps 1 to 3 already give useful programs: concurrent work with deadlines, on simulated time. Step 4 can be late because step 3 has the same meaning. Step 7 needs only steps 1 to 3.

**First milestone** (steps 1 to 3 cut to what it needs): two tasks passing messages through a channel, with a deadline and a `defer` that waits. Interpreted and compiled print the same for 1,000 seeds. The second is the echo server of `echo.c`, written in Wave.

## 2. How a task becomes C

Built. The two lowerings are:

- **State machines.** What `wave build` does. A function that waits becomes `step f(task *, void *frame)`, which returns `PAUSED`, `CALLS`, `DONE` or `GONE` (cancelled). One thread runs all tasks.
- **Threads.** `wave build FILE --threads`, an option that the usage leaves out, for `tools/fuzz.py` and `tests/programs.rs`. Each task has a thread with an ordinary stack, and only the holder of a baton runs. It is simple enough to be believed, so the other is compared with it.

Both sit on one runtime: same queue, scopes, timers and operations. The emitter walks the tree once and writes the same C for both. `src/emit/frames.rs` holds what differs: how a pause is written, how a function that waits is called, and what lies in a frame.

A loop that sleeps and then sends, as it is compiled (names shortened, one way out left out):

```c
struct produce_frame {
  int at, depth; wave_tx p0; int64_t p1; out_unit_closed ret;   // what a caller fills in and reads
  int64_t i, end, r;                                            // what is needed after a pause
  union { wave_wait wait; block_frame block; } callee;          // one at a time
};

static step produce(task *t, void *frame_) {
  produce_frame *frame = frame_;
  step s;
  switch (frame->at) { case 1: goto resume1; case 2: goto resume2; }
  for (frame->i = 0, frame->end = frame->p1; frame->i < frame->end; frame->i++) {
    int64_t v = rem_i64(frame->i, 2, 0xc0000001e);              // needed before the pause only
    ...
    if ((s = wave_sleep(t, &frame->callee.wait, frame->r, 0xc0000000f)) == PAUSED) {
      frame->at = 1;
      return PAUSED;
      resume1: s = wave_waited(&frame->callee.wait);
    }
    t->gone = s == GONE;
    if (UNLIKELY(t->gone)) { ...; goto leave; }                 // the same way out as in the other lowering
    ...
    frame->callee.block.at = 0; frame->callee.block.lent = slot;
    resume2: ;
    if ((s = block(t, &frame->callee.block)) <= CALLS) { frame->at = 2; return s; }
  }
  leave: ;
  return t->gone ? GONE : DONE;
}
```

- **Temporaries.** The walk already writes every call and every operation as a statement of its own and names each result, in the order in which Wave evaluates. So a pause always stands between two statements, and expressions need no pass that flattens them.
- **What is alive.** There is no IR, and none was needed. Every variable of the C has a name of its own and is declared through one function, and every way through the text goes down the page, except for loops. So once a function is written, a pass over its text sees from where to where each variable is needed: to its last use, to the end of a loop that comes back to it, or to the end of its C scope if its address is taken. If a place to go on from lies in between, it moves into the frame; otherwise it stays a C local. Two of one type share a field if the one is over before the other begins.
- **What that saves [measured].** All locals in the frame, over the programs in `tests/tasks/`: 114 KB. Only those that cross a pause: 78 KB. With shared fields: 74 KB. A `defer` that waits is written once for each way out, so there sharing saves up to 40%. Looking closer at addresses that are taken only for the length of a call would have saved another 3% and was left out.
- **Going on.** `switch` and `goto` at the top, into blocks and loops alike. C allows that, since no array here has a length that is only known at run time.
- **Cancelled.** `t->gone` is the one truth in both lowerings: set where a wait was cut off, off while cleanup runs, on again on the way out.
- **Which functions wait.** Each copy decides for itself. `fn each(f: fn(i64)) needs { await f }` is a plain C function where the `f` it gets never pauses. An `access fn` or `iter fn` that does not wait has a second copy for blocks that do.
- **Accessors.** The body of a `with` or `for` is a step function with a frame beside that of the accessor, which holds a pointer to it.
- **Function values.** Whoever makes a function value lends room for one call of it, since only it knows the size, and says so in the value. If several tasks use the value at once, the others take their frames from the heap. A name in a call that is written `await box` lends nothing, because it may lead back to the function it is in.
- **Deep chains.** Such a call, and each `await box`, has a `wave_box` in front of its frame. The task keeps a chain of them and `wave_drive` goes on in the innermost, so a chain of any depth takes no C stack, and coming back to it takes no longer than for the first call. Embedded frames are reached by calling down from there.
- **Depth.** `depth` lies in the frame, so all three ways of running trap at the same call.
- **Sockets, files and C that waits.** What the driver or a helper thread holds a pointer to lies in the frame like any `wave_wait`: the operation itself, the path it was given, the arguments of the C function and room for its result. What was lent to the operation belongs to a caller, whose frame does not move or end before it is over. One thread runs the tasks, so it also talks to the driver.
- **Time to compile [measured].** `wave build` of the two largest programs in `tests/tasks/`: 0.56 s and 0.61 s, against 0.47 s and 0.82 s with threads, each timed once on a busy computer.

`tests/tasks/` runs in all three ways, and `tools/fuzz.py` compares them on random programs. Clang's address sanitizer runs there with `detect_stack_use_after_return`, which finds a pointer to a variable that should have been in the frame.

## 3. libratev

**It fits sockets, waking and cancelling. It is a poor fit for files.** The echo prototype ran about 1,900 rounds and 49 MB from two threads, with timeouts and with clients that are silent, deaf or cancelled. About 100 operations were cancelled in flight, and 8 completed although they were called back. It was clean under the address, undefined-behaviour and thread sanitizers, and nothing was left over. Three planted bugs were each found **[tested]**. libratev's own `driver_test` passed here, also under those sanitizers. I did not rerun its proofs.

- **Who owns the buffer.** The driver, always. `push` copies outgoing bytes in; `take` copies incoming ones out after completion. So no Wave memory is ever known to the kernel, and a second-class reference held across an `await` needs no pinning.
- **Cancelling.** Ask the driver to call the operation back, then wait for its one answer. If it says cancelled, the task ends. If it happened anyway, the result is delivered, and the task ends at its next operation. Otherwise an accepted connection is lost (planted bug 3).

| Mismatch | Who gives way |
|---|---|
| File operations block the thread on kqueue and epoll, and Windows has none; no rename, delete or directory listing **[read]** | **Wave's runtime**: files go to the helper threads that waiting externs need anyway |
| No name lookup, no processes, no terminal | **Runtime**: helper threads; `posix_spawn` |
| A driver belongs to the thread that opened it | **Wave**: a task stays on its thread in 0.3 |
| Accept never waits: wait for readable, accept, and again on `EAGAIN` | **Binding** |
| A send may be partial | **Binding**: loop. So a cancelled `net.write` may have sent a part |
| A cancelled connect may go on in the kernel | **Binding**: close the socket |
| Operations with data need user numbers under 2^20 and not 0 | **Binding**: slot table with a generation |
| Leaving with data in flight leaks it unless drained | **Binding**: always drain |
| Timers are driver operations | **Binding**: own heap, which the virtual clock needs too |
| A socket or file is set non-blocking for everyone who shares it | **Binding**: never give it standard input or output |
| On macOS an empty poll costs 12.5 µs, since `kevent` with a zero timeout does. With `KEVENT_FLAG_IMMEDIATE` it is 0.27 µs **[measured]** | **libratev**: small change to `kqueue.c` |
| Apache-2.0 with a NOTICE, inside an MIT compiler and every program it builds | **Owner** decides |
| Wave pipes one C file to Clang; libratev is about eight | **Build**: compile once and cache (0.3 s here) |
| The simulated runtime and later `core` need other drivers | **Runtime**: one small table of functions, libratev being one of its rows |

The roadmap's three questions:

1. **Copy or lend?** Copy. Up to 4 KB the difference is within the spread. At 64 KB lending saves about a third (64 against 40 µs a round trip). Lend later, for `blob`, without changing the language.
2. **How does a cancelled operation map to a finished one?** As above; tried and tested.
3. **Linux before 6.10?** By libratev's text the epoll backend keeps the same contract. **Not tried**: no Linux was available.

### What a wait costs [measured]

Median of 9, from two runs on a busy machine; the spread of a single row was usually 5 to 25%, at worst twofold.

| | |
|---|---|
| Wait ended by another task, state machine | 5 to 6 ns |
| The same with a thread per task | 2.0 and 4.4 µs |
| Round trip, 64 B, one connection: tasks / libratev by hand / kqueue by hand | 24.2 / 24.0 / 23.1 and 32.2 / 31.3 / 27.8 µs |
| 64 B, 64 connections | 14.3 / 13.5 / 12.0 and 16.2 / 15.4 / 13.4 µs |
| 4 KB, 64 connections | 16.0 / 15.5 / 13.1 and 19.7 / 18.3 / 14.9 µs |
| 64 KB, 16 connections | 48.6 / 63.5 / 32.7 and 48.9 / 65.6 / 34.5 µs |

Tasks add 1 to 8% over the same thing by hand on libratev, which is inside the spread. libratev itself is 1.05 to 1.3 times plain kqueue for small messages, and 1.2 (lent) to 1.9 (copied) at 64 KB. At 64 KB the tasks beat the hand-written copying version; the ring size and the extra allocation do not explain it, so do not read that row as a gain. These are hand lowerings. What the emitter reaches is unknown.

## 4. One meaning, three ways to run

- **The schedule is part of the language's test runtime**, not an accident: ready tasks run in order; `spawn` puts the child at the end and the parent goes on; timers fire by due time, then by age; virtual time moves only when nothing is ready. A seed may pick another ready task instead.
- **Interpreter.** It is a recursive walker with `Rc` values, so it cannot pause midway. Give each task a thread and a value stack of its own and pass a baton. References then name a task and a slot. This keeps the walker; the price is a small `unsafe` wrapper to send `Rc` values under the baton. The alternative, a machine with an explicit stack, is a rewrite. Its cost is unknown until tried, so try it first in step 2.
- **Tests** always get the simulated runtime: `clock` reads virtual time, files live in memory, and `net` is a table of addresses with a pair of bounded byte queues for each connection. `wave run` uses real io. `test` blocks need `par` added to the effects they may use.
- **Random programs.** `fuzz.py` learns `nursery`, `spawn`, `within`, channels, `sleep` and waiting `defer`s, over simulated io only. It runs interpreter, baton and state machine with several seeds and compares output. Real io is not compared, since the kernel picks the order.
- `agree.c` shows that this works: one program, both lowerings, 2,000 seeds and 62,934 events gave equal traces (1,227 ended well, 176 failed, 597 timed out). Of 380 repeats in another order, 343 gave another trace, so seeds do something. Cleanup left unshielded on purpose was found **[tested]**. It does not cover accessors or closures that wait.
- **Thread sanitizer.** The state machine and real io run under it as they are. The baton build checks the hand-over only, since the baton itself orders everything. It earns its keep in step 7. It cannot see races on tasks that share one thread; there the proofs and the checker carry the weight.

## 5. Holes in the spec, by weight

1. **Do tasks run on other threads?** `par` means that they do, yet no example that spawns has it. → In 0.3 a nursery's tasks stay on their thread and `spawn` needs `alloc`. Only `par for` uses other cores. This also fits libratev.
2. **A `par for` whose body waits is not described**, and the file search needs one. → Write it `await par for`, needing `suspend` and `par`. Each worker drives its own item. The first failure cancels the rest. `break` and `return` out of it are refused. The body captures as `spawn` in a loop does: reads only, plus its own item. It may use channels and atomics.
3. **"Commits or is cancelled, never both" is only true of single operations.** `net.write` and `read_all` are many. → Say so: cancellation is noticed when an operation starts or waits, what happened is delivered, and a cut `net.write` leaves the connection fit only for closing.
4. **A cancelled `net.close(move c)`** must still consume `c`. → Library functions that end a linear value by `move` (`close`, `discard`, `persist`) are shielded.
5. **A nursery that ends early.** Open: `return` or `break` out of the block, a failing block, `defer`s against the join. → Leaving normally waits for the children. If the block fails, the children are cancelled, clean up and are waited for; the first error wins. The block's own `defer`s run before the wait. Children that hold linear values reach their own cleanup, so nothing is lost.
6. **No way to stop a nursery without failing**, which a server's shutdown needs. → For 0.3 a declared error, as in `fail finished`, plus `catch`. Add a statement only if programs show the need.
7. **Cancelled during a `defer`.** Cleanup is shielded, but then: whose clock are the five seconds, how are they set, and what of a nursery inside cleanup? → The clock starts when cleanup first waits after the cancel. A nursery inside is shielded too, with its own `within`. No syntax for the limit in 0.3; it is five seconds. Overrunning ends the process, since there are no isolates yet.
8. **Frames without a size.** A `for` over a recursive `iter fn`, whose body waits, passed `wave check` (`endless.wave`) **[tested]**. → Refused with `E0703` since step 1. A closure called from several tasks at once needs a frame for each.
9. **`timed_out` against finishing at the same moment.** → The nursery fails with `timed_out` only if the timer fired before the last child ended. The schedule makes this exact.
10. **Fairness.** An `await` that need not pause can starve others. → Ready tasks run at most 64 at a time before io is looked at, and an operation that completes at once counts. A loop without `await` still blocks its thread, as the spec says.
11. **Blocking C.** → Helper threads, at most 64, then queue. Lent arguments stay in the frame until the call returns, so a cancelled task waits for it (planted bug 2). A running call counts as something that can wake a task.
12. **Channels.** Unsaid: how `reserve` fails when no receiver is left; the order of items; an unused `tx` in the parent keeps `recv` waiting for ever. → `fail closed`; order of `put`; let the deadlock trap name the sender. Waiting inside a `reserve` block is allowed.
13. **Recursion through `await box`** is not bounded by a stack. → Same limit on calls as elsewhere, and memory of finished tasks is reused while the nursery is open.
14. **Which effect does using a socket need?** Open in the spec; `echo.wave` and `client.wave` differ. → Only `suspend`: `mut conn` in the signature shows it. But `fs.read_all` asks for `io.fs.read`, so one of the two should change.
15. **A failing `accept`** (too many open files) ends the server and cancels all sessions. → Split such errors in `net_err`, so a program can wait and go on.
16. **References across an `await`**: no hole found. Holds across pauses are **[proved]** for the core, and frames never move. The proofs do **not** join cancellation, linear values and nurseries, nor cover task captures of linear values. → Extend `Linear.lean` before step 4 ships.

## 6. What stays unknown until built

The interpreter's speed with batons; anything on Linux (io_uring, epoll) or Windows; whether real programs need lent buffers.

## 7. Decisions for the owner

1. Tasks stay on one thread in 0.3 (hole 1).
2. `await par for`, a change to the grammar (hole 2).
3. The effect for using a socket (hole 14).
4. How a nursery is stopped, and no syntax for the cleanup limit (holes 6, 7).
5. The schedule becomes part of the spec (section 4).
6. libratev: which licence, vendored or fetched, and the `kevent` change there.
7. Files on helper threads rather than on libratev.
8. The missing IR: correct the spec, or build it.

Once these are settled `SPEC.md` needs changes in "Cancellation", "Tasks and frames", "Nurseries", "Data parallelism", "Shared types", "Grammar", "Compiler" step 4 and "The runtime under tasks"; `experiments/README.md` needs a row for this folder; `examples/` needs an echo server without isolates.
