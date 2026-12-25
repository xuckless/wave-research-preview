# Wave in fifteen minutes

Wave is a compiled language without a garbage collector. The checker makes sure that memory is safe, that every failure is
handled, and that a function says which effects it has. A file is one program.

## Commands

```sh
./wave check FILE           # check the file and run its tests and examples
./wave run FILE ARGS…       # check, then run main in the interpreter (slow, for trying things)
./wave build FILE -o OUT    # check, then compile to a native program
./wave explain E0312        # what an error code means, with a wrong and a right program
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
  and may go on over several lines. It ends at the first `"#`; around a text that has one inside, write `r##"…"##`.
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
    var someone = person(name: "Ann", tags: vec.new[string]())
    push(mut someone.tags, "a")
    someone.name = "Bo"
    assert p.x + p.y == 3
    assert someone.name == "Bo" and len(someone.tags) == 1
    assert total(fork(box leaf(1), box leaf(2))) == 3
    assert LIMIT == 100
}
```

- `let` cannot change, `var` can. Integers: `i64`, `i32`, `u8`, `u32` …; floats `f64`, `f32`; `bool`. Convert with `i64(x)`,
  `f64(x)`, `u8(x)`. Integers trap on overflow.
  Floats compare with `==` and `<`, but a type that holds one cannot derive `eq`.
- `string` owns its text and `str` is a view of one. `s[i]` is a byte (`u8`), `s[a..b]` a view, `'a'` a byte.
- `vec[t]` grows, `slice[t]` is a view of one, `map[k, v]` keeps the order of insertion. `option[t]` is `some(x)` or `none`.
- A range has both its ends: `s[1..len(s)]`, `s[0..n]`.
- A type has no second name. `type path = vec[i64]` is refused; write `vec[i64]`, or make it a `struct`.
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

`lookup` may find nothing, so only `with … else` opens it. An `option`, as `find` gives, is opened with `match`. The two are different in a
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

`try` hands a failure on to the caller. `catch e { … }` handles it. A call that can fail needs one of the two.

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

## Files

```wave
import fs

fn load(path: str) -> string fails fs_err needs { suspend, io.fs.read, alloc } {
    var f = try await fs.open(path)
    defer await fs.close(move f)
    try await fs.read_all(mut f)
}
```

A file must be closed on every way out, and `defer` does that. Calls that wait are marked `await`. `fs_err` is `not_found`,
`denied`, `exists`, `not_a_directory`, `is_a_directory`, `not_text` or `io_failed(i64)`.
Only a path needs `io.fs.read` or `io.fs.write`. A function that is given an open `mut f: file` reads it with `suspend, alloc`.

## The library

Functions are called by name, `len(v)`, with no dot. Only `term`, `fs` and `math` are imported and written in front, as in
`term.print`.

| For | Functions |
|---|---|
| all numbers | `min(a, b)`, `max(a, b)`, `abs(a)`, `checked_add(a, b) -> option` |
| `vec` | `vec.new[t]()`, `push(mut v, x)`, `pop(mut v)`, `insert_at(mut v, i, x)`, `remove_at(mut v, i)`, `clear(mut v)` |
| `slice`, and so `vec` | `len(v)`, `v[i]`, `v[a..b]`, `swap(mut v, i, j)`, `sort(mut v)`, `sort_by(mut v, fn(a: t, b: t) { … })`, `sum(v)`; for text `join(v, between) -> string` |
| `map` | `map.new[k, v]()`, `insert(mut m, key, value)`, `lookup(m, key)`, `entry(mut m, key, first)`, `remove(mut m, key)`, `contains(m, key)`, `len(m)` |
| `str` | `len(s)`, `bytes(s)`, `trim(s)`, `find(s, what) -> option[i64]`, `contains(s, what)`, `starts_with(s, what)`, `ends_with(s, what)`, `parse_i64(s)`, `parse_f64(s)`, both `option` |
| `str`, in pieces | `split(s, by)`, `lines(s)`, `words(s)`; `collect(…) -> vec[string]` |
| `str`, giving a new `string` | `replace_all(s, old, new)`, `repeat(s, times)`, `ascii_upper(s)`, `ascii_lower(s)`, which change only `a` to `z` |
| `string` | `append(mut s, more)`, `string.from_code(u32) -> option[string]`, `string.from_bytes(slice[u8]) -> option[string]` |
| `option` | `is_some(o)`, `unwrap_or(move o, other)` |
| any | `replace(mut place, new)` puts a new value there and gives back the old one |
| `math` | `math.sqrt(x)`, `math.floor(x)`, `math.round(x)`, `math.pow(x, y)` |
| `term` | `term.print(s)` writes a line, `term.print_error(s)`, `term.read_line() -> option[string]` |
| `fs` | `fs.open(path)`, `fs.read_all(mut f)`, `fs.close(move f)`, `fs.size(path) -> i64`, `fs.list(path)`, a `vec` of entries with a `name` and a `kind` |
