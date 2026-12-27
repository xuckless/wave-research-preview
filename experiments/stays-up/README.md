# Stays up

Do the servers stay well for days? Four of them on 127.0.0.1, as `wave build` makes them: `chat` (examples/room.wave over ws),
`http` and `https` (`site/`: templates, files, a planted trap), `echo` (tests/websockets over wss). One client with good and broken
traffic, about 50 requests a second.

Start, from the repository, after `cargo build --release` (Linux, `cc`, `openssl`, Python 3.9 or newer):

    nice python3 experiments/stays-up/run.py

It runs in the front and names its folder (`runs/DATE-TIME`, or `--out`). `--seed` repeats the choices of the client.
Stop with Ctrl-C or `kill -TERM` on `run.py`: the servers are asked to end, and `end.txt` says whether they did and how long it
took. If `run.py` is killed, the system kills the rest with it. Exit code 1 means that something was odd.

Read:

    python3 experiments/stays-up/summary.py [FOLDER]

- `odd.txt`: written at once. A wrong answer, a server that ended or wrote anything but its planted trap, no answer for 15 min,
  more than two cores or 1 GB, or, after the first hour (`--settle`), the least of the last minute above the most of its second
  half: memory by 16 MB, open files by 12, threads by 4. Why these: see `MARGINS` in run.py. A kind is said once an hour.
- `record-NAME.csv`: each minute for an hour, then each hour. `sessions` are the connections that the server holds, as the system
  shows them, `client_open` those of the client. `slept_s` is how long the machine slept. Nothing restarts a server.
- `wrong.txt`: the first 5 of each server in full. `NAME.log`: the first and last 32 KB of what it wrote.

See that it notices: `python3 experiments/stays-up/plants.py`, 5 min. It runs a copy of each server with a fault in it.

Not covered: IPv6, another machine or a slow network (loopback loses nothing), many connections or high load, more than one core
for a server, a full disk, the clock being set, certificates that run out, `https` as a client, and `serve_room` over TLS (not built).
Memory is seen from outside, so a leak that stays inside what the allocator holds, or below the margin, shows only in the slope.
Of one who has
stopped reading, only how the connection ends is checked. The servers keep their own limits (10 to 60 s): a machine so busy that
the client stands still for longer shows as wrong answers. The record does not count the client's memory.
