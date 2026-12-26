A small HTTP server. `./web` takes no arguments, listens on a free port of 127.0.0.1, prints `port N` as its first line and serves until it is killed.

It speaks HTTP/1.1, answers one request on each connection, says `Connection: close` and a `Content-Length`, and closes.

- `GET /hello/NAME` gives `hello NAME` and a line end.
- `POST /count` has a whole number as its body, of which `Content-Length` tells the length. It is added to a total that begins at 0, and the answer is
  the new total and a line end. A body that is no whole number is `400`, and changes nothing. `GET /count` gives the total.
- `GET /slow` gives `done` and a line end after 300 ms. Other requests are answered meanwhile.
- Any other path is `404`. One of these paths with another method is `405`.
- A request can arrive in several pieces. A client that has not sent all of it after 1000 ms gets `408`.
- What is no HTTP request is `400`. A client that leaves early disturbs nobody.
