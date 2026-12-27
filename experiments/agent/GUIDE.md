# Wave in fifteen minutes

Wave is a compiled language without a garbage collector. The checker makes sure that memory is safe, that every failure is
handled, and that a function says which effects it has. A file is one program.

## Commands

```sh
./wave check FILE           # check the file and run its tests and examples
./wave run FILE ARGS…       # check, then run main in the interpreter (slow, for trying things)
./wave build FILE -o OUT    # check, then compile to a native program
./wave explain E0312        # what an error code means, with a wrong and a right program
./wave explain              # the usage, and the names of the modules of the library
./wave explain proc         # all types and functions of a module of the library, with their signatures
./wave check --fix FILE     # make the fixes that need no decision, then check
```

## Finding your way in a large file

Two commands answer questions about one definition, as JSON. In `shop.wave`, the function `total` is called `shop.total`, and a type or a
constant is named the same way. A test is `'shop.test "areas"'`.

```sh
./wave context shop.wave shop.total   # what one needs to know to change it
./wave facts shop.wave shop.total     # what it may do when it runs
```

- `context` gives the text of the definition, the signatures of what it uses, the types it speaks of, two tests or examples that reach it, and
  every place that uses it, under `callers`. Asked about a type, it lists every function that a change of the type touches. It also answers while
  the bodies of functions have errors. `--budget 8000` allows a longer answer than 4000 tokens; what does not fit is named under `omitted`.
- `facts` lists where it may trap and through which calls, which checks run, its stack, its loops, and through whom it needs each effect.

## A whole program

```wave
import term

type shape = enum { circle(f64), square(f64) } derives show

fn area(s: shape) -> f64 needs {} {
    match s {
        circle(r) => 3.14 * r * r,
        square(a) => a * a,
    }
}

pub fn main(args: vec[string]) -> u8 needs { io.term, alloc } {
    if len(args) < 2 {
        term.print_error("usage: shapes SIZE")
        return 2
    }
    match parse_f64(args[1]) {
        some(x) => term.print("a square of {x} has area {area(square(x))}"),
        none => {
            term.print_error("not a number: {args[1]}")
            return 1
        },
    }
    0
}

test "areas" { assert area(square(2.0)) == 4.0 }
```

- `args[0]` is the program's name. `main` may give back a `u8`, the exit code.
- The last expression of a block is its value. There are no semicolons: a new line ends a statement. `if` and `match` are expressions.
- An arm of a `match` is a value. A statement in it stands in braces: `some(x) => { total = x }`, `none => { assert false }`.
- `{x}` inside a text puts a value there. Write `\{` for a plain `{`, and `}` as it is: `"\{\"a\":[\{}]}"` is the text `{"a":[{}]}`. Any value can stand there, as in
  `"{count_of(m, "a")}"`. Escapes: `\n \t \r \\ \" \{ \u{1f600}`.
- In a raw text, `r#"…"#`, nothing is special, so JSON stands in it as it is: `r#"{"a":[{}]}"#`. It has no escapes and holds no values,
  and may go on over several lines, which is how it gets a line end: `\n` in it is two characters. It ends at the first `"#`; around a
  text that has one inside, write `r##"…"##`.
- Every function writes `needs { … }`, its effects: `alloc` for heap memory, `io.term`, `io.fs.read`, `suspend` for waiting.
  Write `needs {}` for none.

## Values and types

```wave
type point = copy struct { x: i64, y: i64 } derives eq, show
type person = struct { name: string, tags: vec[string] } derives eq, show
type tree = enum { leaf(i64), fork(box[tree], box[tree]) }

const LIMIT: i64 = 100

fn total(t: tree) -> i64 needs {} {
    match t {
        leaf(n) => n,
        fork(a, b) => total(a) + total(b),
    }
}

test "values" {
    let p = point(x: 1, y: 2)
    var someone = person(name: "Ann", tags: [])
    push(mut someone.tags, "a")
    someone.name = "Bo"
    assert p.x + p.y == 3
    assert someone.name == "Bo" and len(someone.tags) == 1
    assert total(fork(box leaf(1), box leaf(2))) == 3
    assert LIMIT == 100
}
```

- `let` cannot change, `var` can. Integers: `i64`, `i32`, `u8`, `u32` …; floats `f64`, `f32`; `bool`. Convert with `i64(x)`,
  `f64(x)`, `u8(x)`. Integers trap on overflow, and `i64(x)` of a number with a fraction traps: `i64(math.floor(x))` or `math.round`.
  Floats compare with `==` and `<`, but a type that holds one cannot derive `eq`.
- `string` owns its text and `str` is a view of one. `s[i]` is a byte (`u8`), `s[a..b]` a view, `'a'` a byte.
- A constant may be a table of texts, `const KEYWORDS: array[str, 3] = ["if", "else", "for"]`, or a file of the package, taken when the program is
  checked: `import embed`, then `const PAGE: str = embed.text("pages/index.html")`, or `embed.bytes(…)` for a `slice[u8]`.
- `[a, b]` is an array, which cannot grow, unless a `vec` is wanted: `var v: vec[i64] = [a, b]`.
- `vec[t]` grows, `slice[t]` is a view of one, `map[k, v]` keeps the order of insertion. `option[t]` is `some(x)` or `none`.
- A range has both its ends: `s[1..len(s)]`, `s[0..n]`.
- A new name in a pattern may not be the name of a constant, or of a variant of any type in the file. Where `enum { key(string) }` stands
  somewhere, `some(key) => …` is refused; write `some(k) => …`.
- Your own type or variant hides a function of the library that has its name: with a type `entry` of your own, `entry(mut m, k, 0)` tries to
  build yours. A function of your own with such a name is refused where both fit.
- An empty text is `""`. These words cannot be names: `and or not in if else match for while with fail try catch copy move mut
  box all any test type fn` and a few more.
- There are no null values, no classes, no exceptions and no `++`. Logic is written `and`, `or`, `not`.
- A type that contains itself needs a `box` or a `vec` in between.

## Loops

```wave
fn sums(v: slice[i64]) -> i64 needs {} {
    var total = 0
    for x in v { total += x }
    for i in 0..len(v) { total += v[i] * i }
    var n = 3
    while n > 0 {
        n -= 1
        if n == 1 { continue }
        total += n
    }
    while true { break }
    total
}
```

`for k, v in m` walks a map. `for mut x in v` can change the elements.

## Who owns what

```wave
type note = struct { text: string }

fn size(n: note) -> i64 needs {} { len(n.text) }
fn add_line(n: mut note, line: str) needs { alloc } {
    append(mut n.text, line)
    append(mut n.text, "\n")
}
fn into_text(n: move note) -> string needs {} {
    let note(text) = move n
    text
}

test "modes" {
    var n = note(text: "")
    add_line(mut n, "one")
    assert size(n) == 4
    let other = copy n
    let text = into_text(move n)
    assert text == other.text
}
```

- A parameter is read by default. `mut` lets the function change it, `move` hands it over. The caller writes the same word.
- Building a struct, an enum or a `box`, `push` and `insert` all take what they are given: `leaf(move x)`, `box move x`,
  `push(mut v, move x)`. A value that a call has just returned needs no `move`.
- `let s = args[1]` names what is in there, without a copy. While `s` is there, `args` can be read and not changed. To keep it,
  store it or change it, take a copy: `var s = copy args[1]`.
- A value that nothing uses is an error. Drop it with `_ = pop(mut v)`.
- Something moved cannot be used again. `copy x` makes a second one.
- `match x` only looks, so its names are lent and given away as `copy name`. `match move x` takes `x` apart, and its names own their parts.
  What a call has just made is taken apart without a `move`: `match f(a) { some(x) => x, none => "" }`.
- What is moved on one way through an `if` or a `match` is moved on every way, unless its value is what the function gives back. `_ = move x` lets go of it on the others.
- Nothing is copied silently, except numbers, `bool` and types declared `copy`.

A function may give back a view into a parameter. It then says from which one:

```wave
fn first_word(s: str) -> str from s needs {} {
    match find(s, " ") {
        some(i) => s[0..i],
        none => s,
    }
}

test "views" {
    var s = "two words"
    {
        let w = first_word(s)
        assert w == "two"
    }
    append(mut s, "!")
    assert s == "two words!"
}
```

While `w` is there, `s` can be read and not changed. `w` is there until its block ends. Views cannot be stored in a struct,
an enum or a vec: store a `copy`.

`from` can name a field instead. Then only that field is held, and the others may change meanwhile:

```wave
type parser = struct { text: string, at: i64 }

fn rest(p: parser) -> str from p.text needs {} { p.text[p.at..len(p.text)] }

test "only the text is held" {
    var p = parser(text: "ab", at: 0)
    let r = rest(p)
    p.at += 1
    assert r == "ab"
}
```

`with` opens a place for the length of a block:

```wave
fn count_all(words: slice[string]) -> map[string, i64] needs { alloc } {
    var counts = map.new[string, i64]()
    for w in words {
        with mut n = entry(mut counts, w, 0) { n += 1 }
    }
    counts
}

fn count_of(m: map[string, i64], key: str) -> i64 needs {} {
    with n = lookup(m, key) { n } else { 0 }
}
```

`lookup` may find nothing, so only `with … else` opens it. An `option`, as `find` gives, is opened with `match`, or with
`else` where only the value matters: `find(s, ",") else { len(s) }`. The two are different in a
signature: `-> json? from v` lends a part of `v` or nothing, and `-> option[json]` gives away a value of its own or nothing.

```wave
fn longest(words: slice[string]) -> string? from words needs {} {
    if len(words) == 0 { return none }
    var best = 0
    for i in 1..len(words) { if len(words[i]) > len(words[best]) { best = i } }
    some(words[best])
}

fn joined_twice(s: str) -> option[string] needs { alloc } {
    if len(s) == 0 { none } else { some("{s}{s}") }
}

test "lent and given" {
    let w = ["a", "bcd"]
    with best = longest(w) { assert best == "bcd" } else { assert false }
    let twice = match joined_twice("ab") {
        some(t) => t,
        none => "",
    }
    assert twice == "abab"
}
```

## Failure

```wave
type age_err = enum { not_a_number(string), too_old(i64) } derives eq, show

fn age(s: str) -> i64 fails age_err needs { alloc } {
    let n = match parse_i64(s) {
        some(n) => n,
        none => fail not_a_number(copy s),
    }
    if n > 150 { fail too_old(n) }
    n
}

fn both(a: str, b: str) -> i64 fails age_err needs { alloc } { try age(a) + try age(b) }

fn age_or_zero(s: str) -> i64 needs { alloc } {
    age(s) catch e { 0 }
}

test "failure" {
    assert age_or_zero("x") == 0
    assert catch age("200") == err(too_old(200))
}
```

`try` hands a failure on to the caller. `catch e { … }` handles it. A call that can fail needs one of the two. To look at both ends of it,
write `match catch age(s) { ok(n) => …, err(e) => … }`.

A function that calls itself on what a stranger sent takes the depth it may go as a parameter and fails behind it. The stack is not
endless, a program cannot ask how much is left, and a full one is a trap:

```wave
type too_deep = enum { too_deep(i64) }

// How many brackets stand inside each other, up to `most` of them.
fn depth(s: str, at: mut i64, most: i64) -> i64 fails too_deep {
    var deepest = 0
    while at < len(s) and s[at] == '(' {
        if most == 0 { fail too_deep(at) }
        at += 1
        deepest = max(deepest, 1 + try depth(s, mut at, most - 1))
        at += 1
    }
    deepest
}
```

`json` does the same with `deepest`. What cannot be bounded so runs in `isolate.run`, where a full stack ends only that work.

## Passing functions

```wave
fn each_twice(v: slice[i64], f: mut fn(i64)) needs { f } {
    for x in v {
        f(x)
        f(x)
    }
}

fn checked(v: slice[i64], ok: fn(i64) -> bool fails string) -> i64 fails string needs { ok } {
    var n = 0
    for x in v { if try ok(x) { n += 1 } }
    n
}

test "closures" {
    var total = 0
    each_twice([1, 2, 3], fn[mut total](x: i64) { total += x })
    assert total == 12
}
```

A closure lists what it changes, `fn[mut total]`, or takes, `fn[move x]`. It can only be passed down, not stored.
Two closures in one call cannot both change the same variable: give each its own, or pass one closure that does both.
`needs { f }` means "whatever `f` needs".

## Text in pieces

```wave
fn second(line: str) -> i64 needs { alloc } {
    let fields = collect(split(line, ","))
    if len(fields) < 2 { return 0 }
    unwrap_or(parse_i64(trim(fields[1])), 0)
}

test "pieces" {
    var total = 0
    for line in lines("a, 1\nb, 2\n") { total += second(line) }
    assert total == 3
    assert join(["a", "b"], "-") == "a-b"
}
```

`split`, `lines` and `words` give views, which a `for` goes through without a copy. To count, index or keep them, `collect`
copies them into a `vec[string]`.

A `str` is never pointed anywhere else, so it cannot be narrowed in a loop (`E0209`). Move an index instead:

```wave
fn last_field(s: str) -> str from s needs {} {
    var at = 0
    while true { if find(s[at..len(s)], ",") is some(i) { at += i + 1 } else { break } }
    s[at..len(s)]
}
```

## Files

```wave
import fs

fn load(path: str) -> string fails fs_err needs { suspend, io.fs.read, alloc } {
    var f = try await fs.open(path)
    defer await fs.close(move f)
    try await fs.read_all(mut f)
}
```

A file must be closed on every way out, and `defer` does that. Calls that wait are marked `await`.
A file is written whole beside its place and then put there, or has lines put behind its end, `fs.open_append(path)`:

```wave
import fs

fn save(path: str, text: str) fails fs_err needs { suspend, io.fs.write } {
    var t = try await fs.create_temp(path)
    errdefer await fs.discard(move t)    // `defer` would not do: `persist` moves `t`
    try await fs.write(mut t, bytes(text))
    try await fs.persist(move t, path)
}
```
 `fs_err` is `not_found`,
`denied`, `exists`, `not_a_directory`, `is_a_directory`, `not_text` or `io_failed(i64)`.
Only a path needs `io.fs.read` or `io.fs.write`. A function that is given an open `mut f: file` reads it with `suspend, alloc`.

## Waiting, and several things at once

A function that waits, for a file, the network, the clock or another task, has `suspend` in its `needs`, and every call of it is marked
`await`. With a failure as well, it is `try await f()` or `await f() catch e { … }`, never both `try` and `catch`.

A nursery holds tasks. Its block ends when all of them have ended, so no task is ever left behind. `spawn` starts one:

```wave
import fs

fn load(path: str) -> string fails fs_err needs { suspend, io.fs.read, alloc } {
    var f = try await fs.open(path)
    defer await fs.close(move f)
    try await fs.read_all(mut f)
}

fn load_both(a: str, b: str) -> string fails fs_err needs { suspend, io.fs.read, alloc } {
    var left = ""
    var right = ""
    try await nursery n {
        spawn(n, fn[mut left] { left = try await load(a) })
        spawn(n, fn[mut right] { right = try await load(b) })
    }
    "{left}{right}"
}
```

- The closure of a `spawn` lists what the task changes, `fn[mut left]`, and what it takes along, `fn[move c]`. What it only reads needs no mention.
- A task may read and change only what was made outside of the nursery's block. Anything made inside, such as the variable of a loop, it has to
  take: `fn[move i]`. A task that is started in a loop cannot change a variable outside; it sends what it has through a channel.
- What a task changes or reads is held until the nursery ends.
- A task has no result. It puts what it found into a variable or a channel.
- When a task fails, the others are cancelled, and the nursery fails with that error. So a task that must not end the others handles its own failures.
- `nursery n within ms(500) { … }` cancels everything in it after that time and fails with `timed_out`. It needs `io.clock`, and also stands
  around a single slow call.
- All tasks of a nursery take turns on one thread, so nothing happens between two `await`s. A task that computes for long holds up the others.
  One that never has to wait at its `await`s does not: the others go on after 64 of them, so nobody sleeps for that.
- A queue still fills up when one task puts in lines and another writes each to a socket, which takes far longer. Decide who waits then: `send` holds up
  whoever puts them in, and `offer` says that there is no room.
- Cancelled tasks still run their `defer`s, which may wait.
- `nursery[4] n` runs at most four tasks and needs no `alloc` for them: `await spawn(n, …)` waits for a free place. If its tasks wait for something
  that the block does only after its `spawn`s, such as a `recv` of what they send, nothing goes on (`deadlock`): do that in a task, started first in
  a nursery around this one.

### Channels and signals

```wave
import channel
import clock

fn squares(count: i64, out: move channel.sender[i64]) fails channel.closed needs { suspend, io.clock } {
    for i in 0..count {
        await clock.sleep(ms(10))
        try await send(out, i * i)
    }
}

fn sum_of_squares(count: i64) -> i64 fails channel.closed needs { suspend, io.clock, alloc } {
    let channel(tx, rx) = channel.new[i64](4)
    var total = 0
    try await nursery n {
        spawn(n, fn[move tx] { try await squares(count, move tx) })
        for await x in rx { total += x }
    }
    total
}

test "channel" { assert (catch await sum_of_squares(4)) == ok(14) }
```

- `channel.new[t](16)` has room for 16 items. `send(tx, move x)` waits for room, and fails with `channel.closed` when there is no receiver any
  more. `offer(tx, move x)` never waits: it is false, and the item is gone, when there is no room. It needs `par`.
- What must be closed, such as a connection, is sent in two steps, so that it is never lost: `with slot = try await reserve(tx) { put(move slot, move c) }`.
- `for await x in rx { … }` ends once every sender is gone, and `await recv(rx)` gives an `option`, `none` from then on. A `tx` that you still
  hold is a sender too, so give the last one away.
- `poll(rx)` never waits: `item(x)`, `empty` or `over`. Use it after a `recv`, to take along what else is there. It needs `par`.
- `copy tx` makes another sender. Several tasks may `recv` from one `rx`, and each item goes to one of them.
- `let done = signal.new()` (`import signal`), `notify(done)`, `await wait(done)`: one `notify` ends one `wait`, also if it comes first.

### Every core

`par for x in list { … }` runs its items on all cores, and needs `par`. `await par for` does it with items that wait, and has a limited number of
them under way. An item cannot change what is outside: use a channel, or an `atomic` (`let hits = atomic.new(0)`, `_ = add(hits, 1)`, `load(hits)`).

### The network and other programs

```wave
import net

fn greet(c: mut net.conn) fails net_err needs { suspend, alloc } {
    let name = try await net.read(mut c, 100)
    try await net.write(mut c, bytes("hello, "))
    try await net.write(mut c, name)
}

fn visitor(c: move net.conn) needs { suspend, alloc } {
    var conn = move c
    defer await net.close(move conn)
    await greet(mut conn) catch _ { }
}

fn serve(l: mut net.listener) fails net_err needs { suspend, io.net.listen, alloc } {
    try await nursery n {
        while true {
            let c = try await net.accept(mut l)
            spawn(n, fn[move c] { await visitor(move c) })
        }
    }
}

fn ask(addr: str, name: str) -> string fails net_err needs { suspend, io.net.connect, alloc } {
    var c = try await net.connect(addr)
    defer await net.close(move c)
    try await net.write(mut c, bytes(name))
    try await net.finish(mut c)
    try await net.read_all(mut c, 10_000)
}

fn try_it(got: mut string) fails net_err | timed_out needs { suspend, io, alloc } {
    var l = try await net.listen("127.0.0.1:0")
    defer await net.close(move l)
    let addr = "127.0.0.1:{net.port(l)}"
    try await nursery n within sec(1) {
        spawn(n, fn[mut l] { try await serve(mut l) })
        got = try await ask(addr, "Ann")
    }
}

test "greeted" {
    var got = ""
    await try_it(mut got) catch _ { }
    assert got == "hello, Ann"
}
```

- `net.conn`, `net.listener` and `fs.file` must be closed on every path. A parameter cannot be changed, so whoever is given one by `move` writes
  `var conn = move c` first.
- `net.read(mut c, most)` gives what is there, which may be a part of a message or several. Nothing means that the other end sends no more.
- Two tasks can use one connection at once, one for each half: `mut c.incoming` to read and `mut c.outgoing` to write. Their types are
  `net.reading` and `net.writing`. A closure takes only whole variables, so give a half a name, `with mut r = c.incoming { … fn[mut r] … }`, or start
  the tasks in a function that has the halves as parameters.
- In a `test` the network is in memory and the clock is virtual, so that ten seconds take no time. `wave run` uses the real ones.

`import http` has HTTP/1.1: `try await http.serve(move l, http.server_defaults(), settings, answer)` and `http.get(address, http.client_defaults())`.
`serve` runs `answer` in an isolate, where it cannot reach what requests change, such as a store. For that there is
`http.serve_asking(move l, limits, settings, answer, outside)`: `answer(m, settings, ask)` calls `await ask(question)`, which runs `outside`, and
gets a copy of its answer. The store stands in a `mutex` that `outside` captures. SPEC.md, "HTTP", has a whole one.
A database is C, which `outside` gets to none of: one task beside the server owns the connection, and `outside` sends it each question with a
channel for the reply (`experiments/ports/rest/sqlite`). A call of C that waits holds each linear `cptr` it is lent as `mut` would: `var` or `mut`.

```wave
import proc

fn listing(dir: str) -> string fails proc_err needs { suspend, io.proc, alloc } {
    var c = proc.command("ls", ["-l"])
    c.dir = some(copy dir)
    let f = try await proc.run(c)
    if f.ending != exited(0) { return "" }
    unwrap_or(string.from_bytes(f.out), "")
}
```

## The library

This is the most used part of it. `./wave explain MODULE` shows everything that a module has.

Functions are called by name, `len(v)`, with no dot. Only `term`, `fs`, `math`, `clock`, `net`, `proc`, `rand` and `env` are imported and
written in front, as in `term.print`. `channel`, `signal` and `atomic` are imported too, but only `new` has the name in front.

Further modules, such as `json`, `text`, `utf8`, `pattern`, `heap` and `flags` (`./wave explain` names all), are imported, and their functions
and types have the module in front, `text.find_last`, `json.member`; a function for a type of the module may leave it out, `push(mut jobs, x)`
for a `heap`. A type called like its module has nothing in front: `json`, `pattern`. A type of your own cannot have the name of a type of the
library, such as `store`.

| For | Functions |
|---|---|
| all numbers | `min(a, b)`, `max(a, b)`, `abs(a)`, `checked_add(a, b) -> option` |
| `vec` | `[a, b]` and `[]` where a `vec` is wanted, `vec.new[t]()`, `push(mut v, x)`, `pop(mut v)`, `insert_at(mut v, i, x)`, `remove_at(mut v, i)`, `clear(mut v)` |
| `slice`, and so `vec` | `len(v)`, `v[i]`, `v[a..b]`, `swap(mut v, i, j)`, `sort(mut v)`, `sort_by(mut v, fn(a: t, b: t) { … })`, `sum(v)`; for text `join(v, between) -> string` |
| `map` | `map.new[k, v]()`, `insert(mut m, key, value)`, `lookup(m, key)`, `entry(mut m, key, first)`, `remove(mut m, key) -> option`, `contains(m, key)`, `len(m)` |
| `str` | `len(s)`, `bytes(s)`, `trim(s)`, `find(s, what) -> option[i64]`, `contains(s, what)`, `starts_with(s, what)`, `ends_with(s, what)`, `parse_i64(s)`, `parse_f64(s)`, both `option` |
| `str`, in pieces | `split(s, by)`, `lines(s)`, `words(s)`; `collect(…) -> vec[string]` |
| `str`, giving a new `string` | `replace_all(s, old, new)`, `repeat(s, times)`, `ascii_upper(s)`, `ascii_lower(s)`, which change only `a` to `z` |
| `string` | `append(mut s, more)`, `string.from_code(u32) -> option[string]`, `string.from_bytes(slice[u8]) -> option[string]` |
| `option` | `is_some(o)`, `unwrap_or(move o, other)` |
| any | `replace(mut place, new)` puts a new value there and gives back the old one |
| `math` | `math.sqrt(x)`, `math.floor(x)`, `math.round(x)`, `math.pow(x, y)` |
| `term` | `term.print(s)` writes a line, `term.print_error(s)`, `term.read_line() -> option[string]` |
| `fs` | `fs.open(path)`, `fs.read_all(mut f)`, `fs.close(move f)`, `fs.size(path) -> i64`, `fs.real_path(path)`, where a path really leads, `fs.list(path)`, a `vec` of entries with a `name` and a `kind`. All but `close` fail with `fs_err` |
| `channel` | `channel.new[t](room)`, taken apart by `let channel(tx, rx) = …` into a `channel.sender[t]` and a `channel.receiver[t]`; `recv(rx) -> option[t]`, `for await x in rx`, `poll(rx)`, `send(tx, move x)` (fails with `channel.closed`), `offer(tx, move x) -> bool`, and for connections `with slot = try await reserve(tx) { put(move slot, move c) }`; `drain(move rx, f)` hands what is left to `f`, which connections in a channel need |
| `signal` | `signal.new()`, `notify(s)`, `wait(s)`; its type is `signal` |
| `atomic` | `atomic.new(0)`, `load(a)`, `store(a, x)`; `add(a, x)` and `max(a, x)` give back what was there before; its type is `atomic[i64]` |
| `clock` | `clock.sleep(ms(100))`, `clock.now()` in nanoseconds; `ms(n)` and `sec(n)` need no import |
| `net` | `net.listen(addr)`, `net.port(l)`, `net.accept(mut l)`, `net.connect(addr)`, `net.read(mut c, most) -> vec[u8]`, `net.read_all(mut c, limit) -> string`, `net.write(mut c, bytes)`, `net.finish(mut c)` says that nothing more is sent, `net.close(move c)`. `net_err` is `refused`, `disconnected`, `in_use`, `bad_address`, `unreachable` and a few more |
| `proc` | `proc.command(program, args)` with the fields `dir`, `env`, `stdin`; `proc.run(c)` gives `ending`, which is `exited(code)` or `killed_by(signal)`, and the bytes `out` and `error`. Cancelling it kills the program. `proc_err` is `not_found`, `denied` and a few more |
| `rand`, `env` | `rand.secret_range(from, to)`, `env.get(name) -> option[string]`, which fails `env_err` |
