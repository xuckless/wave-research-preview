A chat server. `./chat` takes no arguments, listens on a free port of 127.0.0.1, prints `port N` as its first line and serves until it is killed.

Clients talk to it over TCP. Everything that either side says is lines that end in `\n`.

- The first line of a client is its name, one word. It gets `welcome NAME`, and every other member gets `* NAME joined`. If a member has that name
  already, the client gets `name taken` instead, and the server closes its connection.
- Any other line goes to every other member as `NAME: LINE`. Whoever said it does not get it.
- `/who` is answered with the names of all members, sorted: `members: ann bob cy`. Only the one who asked gets that.
- `/quit` ends the membership, and so does a client that closes its connection. The server closes the connection, and every other member gets
  `* NAME left`. The name is free again.
- All members see everything in the same order.
- A member that does not read must not hold up the others. When more than 1000 lines wait for one, the server lets it go, as if it had quit.
