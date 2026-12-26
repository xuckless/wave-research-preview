A server that keeps values. `./store` takes no arguments, listens on a free port of 127.0.0.1, prints `port N` as its first line and serves until it is killed.

Clients talk to it over TCP. A request is a line that ends in `\n`, and gets one line as its answer. Keys and values are single words.

- `set KEY VALUE` is answered with `ok`. `set KEY VALUE MS` does the same, and the value is gone after that many milliseconds, unless it was set again before.
- `get KEY` is answered with the value, or with `none`.
- `del KEY` is answered with `ok`, or with `none` if there was no value.
- `add KEY N` adds a whole number to the value, or to 0 if there is none, and answers with the sum. If the value is no whole number, the answer is `error`.
- `wait KEY MS` is answered with the value as soon as there is one, which is at once if there is one already. When none came in that many milliseconds, the answer is `none`.
- Anything else is answered with `error`.
- All clients see the same values. The answers to one client come in the order of its requests, and it may send several at once. A client that waits holds up nobody else, and one that leaves
  disturbs nobody.
