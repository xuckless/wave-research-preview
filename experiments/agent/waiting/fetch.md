A program that fetches many things at once. `./fetch MOST DEADLINE FILE`: each line of FILE is an address and a name, such as `127.0.0.1:4000 apple`.

To fetch one, connect to the address, send the name and `\n`, and read until the server closes the connection. The first line of the reply is `ok`,
`busy` or `no`, and everything after that line is the body.

- `ok` and `no` are final. After `busy`, when connecting fails, when the connection ends before a whole first line came, and when a try takes more than
  500 ms, it is tried again after a pause: 100 ms the first time, then 200, then 400. After four tries it has failed.
- At most MOST of them are under way at once, and as many as that while enough are left. They begin in the order of the file. One that pauses is still
  under way, but it holds no connection open.
- DEADLINE is in milliseconds, for everything together. When it is over, the program ends at once, with what it has.
- At the end it prints one line for each line of FILE, in the same order: `apple ok 12` with the number of bytes of the body, `apple no`,
  `apple failed`, or `apple late` for what was not finished at the deadline.
- The exit code is 0 if all are `ok`, otherwise 1.
