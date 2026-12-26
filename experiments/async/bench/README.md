# The rivals of Wave's tasks

Wave has the echo server, a small HTTP server and the tests without io, in `wave/`. This folder holds what they are
measured against, the load generator and the harness.

```sh
python3 experiments/async/bench/run.py > experiments/async/bench/run.out          # a few minutes
python3 experiments/async/bench/run.py --full                                     # about half an hour, 1,000 connections too
python3 experiments/async/bench/run.py --wave BINARY                              # adds Wave's rows
python3 experiments/async/bench/run.py --tasks --full --wave BINARY               # only the tests without io, 20 seconds
```

It needs macOS or Linux, Clang, Python 3, and for their rows Go and Cargo. A rival whose tool is missing is skipped. The
`--full` form opens 1,000 connections and loads the computer for long. It has not been run yet.

## What is compared

| Program | Echo and HTTP | Tasks without io |
|---|---|---|
| `server.c` | C with kqueue by hand, or epoll on Linux | none |
| `go/main.go` | `net` with one goroutine for each connection; `net/http` | goroutines, `sync.WaitGroup`, buffered channels |
| `rust/src/main.rs` | Tokio with one task for each connection; hyper | `tokio::spawn`, `tokio::sync::mpsc`, `Notify` |

`one` means one thread runs everything, as Wave's tasks do: `GOMAXPROCS=1` for Go, `current_thread` for Tokio, one
queue for C. `all` means the default on every core: Go and Tokio as they come, and for C one thread and one queue for
each core. Read the two apart. Wave can only be set against `one`.

| Built with | Flags |
|---|---|
| C servers and load generator | `clang -O3` |
| Go | `go build` |
| Rust | `cargo build --release`, versions pinned in `Cargo.lock` |

## Why it is fair

- The three echo servers do the same: read up to 16 KiB, write all of it, read again.
- All have `TCP_NODELAY` on. Go sets it by default.
- One load generator drives them all. Each connection sends, waits for the whole reply, and sends again.
- Every echoed byte is compared. Messages differ from each other, so a stale or misplaced byte is seen. Before
  measuring, the harness makes sure that a server which spoils one byte is refused.
- Every run has a fresh server. The runs of all servers take turns, and the median is shown with the spread.
- The server's CPU time is read over the measured window only. Its memory is the peak of the whole process.
- No program is tuned, and nothing is vectorised by hand.

## What it does not show

- **HTTP is not the same work in all three.** `net/http` and hyper parse the request, check it, and build headers with
  a date. The C server only looks for the empty line that ends a request, and sends a fixed reply. Its reply is 78
  bytes, the others' 115. So the C row is a floor, not a rival of equal skill.
- **Nothing about networks.** Everything is on `127.0.0.1`. No loss, no delay, no slow peer.
- **Nothing about many cores.** The generator shares the computer with the server. In the trial, at 64 and 256
  connections, all cores gave about the same requests per second as one core, and more generator threads did not raise
  it, although most of the ten cores were not the server's. Two pairs of server and generator at once got only about
  15 % more than one pair, in one short try on a loaded computer. So something they share may be the limit, such as the
  loopback in the kernel; that is not shown. The `all` rows show what more threads cost, not what they can give.
- **Latency is closed loop.** A slow server is asked less often, so its p99 looks better than under a fixed rate.
- **The tasks tests are tiny.** A task there does nothing, and Go and Tokio do not do the same thing: Tokio gives each
  task a handle to wait on, Go counts them down.
- **Tokio's rows of the tasks tests in `run.out` are too slow.** Its runtime was built with io then, and so asked the
  system for news after every 61 tasks, which none of the others does without a socket. That took two thirds of the
  time. The program has it only for the servers now, and `wave/tasks.out` was measured after that.
- **On Linux, `peak MiB` is never less than the harness itself**, since a process that it starts begins with the peak of
  its parent. Read only what stands clearly above the rows beside it.
- **Windows** is not covered.

## Is the generator the limit?

Each row shows `generator`: the share of the window that the busiest generator thread spent on a core. Near 100% the
row measures the generator. The last network table runs the fastest server with 2, 4 and 8 generator threads; the rate
should not rise with them.

## A thing about this macOS

After some thousands of new loopback connections in a few seconds, the computer stops taking new ones for a few
seconds. The client is told that it is connected, and the server never hears of it. This was seen with a second, new
listener at the same time, so it is not one server's fault. The generator therefore opens connections about 1 ms
apart, sends one small exchange on each, and tries again if no answer comes. All of this is before the warm up.
`run.out` counts the retries. No system setting is changed.

## Wave's tasks so far

```sh
wave build experiments/async/bench/wave/tasks.wave -o BINARY
```

`wave/tasks.out` holds a run of the tests without io, on a computer that others used as well. Tasks are state machines on
one thread. Read the rows with this in mind:

- **`spawn` flatters Wave.** Its tasks never wait, so they run one after the other, and none is ever switched. A task
  gives nothing back in Wave, so each sends its number through a channel that has room for it.
- **`wait` and `crowd` are what a wait costs.** Every task waits on one signal, and is woken by the one before it. Go has
  no such signal, so it uses a channel with room for one; Tokio uses `Notify`. In `wait` 400 tasks wait at a time, in
  `crowd` all 100,000. `crowd` also shows what a waiting task keeps: in Wave 224 bytes, 112 for the task and 112 for its
  frame, which `wave facts` reports for functions. Go's goroutines have stacks that begin at 2 KiB and can grow, so
  they pay there for something that Wave's have no need of.
- **Wave's tasks are the smallest that wait.** A frame grows with what is alive in it. Go's rows would hardly change.
- **All three time the work alone**, by their own clock, without the start of the program.
- **With a thread for each task**, as `wave build FILE --threads` still does for comparison, `wait` takes 0.9 s, so
  9 us for a task.
- **`echo` and `http` have not been measured in full.** `wave/echo.out` and `wave/http.out` are short trials. Both
  servers read 16 KiB at a time and set `TCP_NODELAY`. `http one` looks only for the end of a request, so set it
  against the C server. `http.out` has `examples/http.wave` too, which is `examples/server.wave` today, which does what Go and hyper do, but for the date.

## Adding Wave

`--wave BINARY` adds the rows. The binary is run as the Go and Rust ones are:

| Run as | It must |
|---|---|
| `BINARY echo one` | listen on a free port of `127.0.0.1`, print the port and a newline, flush, and echo until stopped |
| `BINARY http one` | the same, and answer every request with `200`, `Content-Length: 13` and `Hello, World!`, keeping the connection |
| `BINARY spawn one` | spawn and join 1,000,000 tasks, at most 10,000 at a time, task `i` returning `i`; print seconds and the sum, or the sum alone |
| `BINARY channel one` | send 0 to 999,999 through a channel of 128 from one task to another; print the same |
| `BINARY wait one` | spawn 100,000 tasks, 400 at a time, that each wait to be woken by the one before; print the same, with their number as the sum |
| `BINARY crowd one` | the same with all 100,000 at a time |

It should read 16 KiB at a time and set `TCP_NODELAY`, or say here that it does not. A mode that the binary does not
have shows as failed.
