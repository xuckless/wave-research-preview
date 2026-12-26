A TCP proxy. `./proxy ADDRESS` listens on a free port of 127.0.0.1, prints `port N` as its first line and serves until it is killed. ADDRESS is the server
behind it, such as `127.0.0.1:4000`.

- For each client it connects to ADDRESS, and passes on every byte in both directions as soon as it comes. Both directions work at the same time.
- When one side says that it sends nothing more, the other side is told so, and the other direction goes on. The connection is over when both have said it.
- When a connection is over, both ends are closed and a line is printed: `closed UP DOWN`, the bytes that went to the server and those that came back.
- When nothing moves in either direction for 700 ms, both ends are closed and `idle UP DOWN` is printed. As long as bytes move in one direction, it is not idle.
- When the server cannot be reached, the client's connection is closed and `unreachable` is printed. When a connection breaks, both ends are closed and
  `broken` is printed. The proxy goes on in any case.
- A client that does not read holds up nobody else.
