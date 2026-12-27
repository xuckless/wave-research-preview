# Diary

## Before writing code
- Read GUIDE.md. It fits in one read and covered most of the syntax. Not in it: JSON, HTTP, flags, patterns, mutexes. Its
  "library" table says "explain MODULE shows everything a module has" but does not list the module names; `./wave explain`
  with no argument shows the usage, not the list. Found the list in SPEC.md ("Modules written in Wave").
- Looked for XML: `./wave explain xml` -> "there is no code and no module of the library `xml`". Clear. I write XML myself.
- chi REST needs a store that requests change. SPEC.md, HTTP: `serve` lends `settings` to isolates, "Something that others
  change ... is not reached from in there, and `serve` has no way yet for `answer` to ask outside for it". Found only by
  reading the paragraph; GUIDE.md does not mention `http` at all. Tried it anyway with a mutex to see the message (below).

## chi REST (rest/rest.wave)

Each entry: what I wanted / what I wrote / what the compiler said / did it lead / tries / where the answer was.

1. A service with a store that requests change. `http.serve(..., mutex.new(0), answer)` -> E0113 `serve` needs a type with
   `isolate.value`, and `mutex[i64]` has none (plus E0203, E0503). Led right: the note "it can change while others have it"
   says why. No way found with `serve`; SPEC.md says so itself. So I wrote the server loop myself on `net` and
   `http.reader`/`writer` with a `mutex`. About 70 lines that `serve` would have done (limits, timeouts, 100-continue, Date).
2. An array of one element for the `/panic` route, Rust's `[i64; 1]`. E0002 unexpected character `;`. My mistake; the message
   does not say how an array of a written length is written. Used a `vec`. 1 try.
3. A field `any: bool`. E0002 `any` is a word of the language. Right and clear. GUIDE.md had listed it; I had not remembered.
   The same again later with a variable `all`. 1 try each.
4. A type `store`. E0102 "`store` is a type of the library's module `store`", then about 20 E0103 "`store` takes 2 type
   arguments". The first line led right; the rest is noise from the same cause. GUIDE.md says "your own type hides a
   function of the library", so I did not expect a library *type* to refuse the name. 1 try.
5. `json.json` for the enum, as `json.member` is written. E0101 "`json` is called like its module, so it has nothing in
   front", with a fix. Right. The rule (a type named like its module has no prefix) is not in GUIDE.md, and
   `explain json` writes all signatures without prefixes, so one cannot tell which names need one.
6. `option[str]` as a result that gives a literal. E0201 `str` is a reference, E0301 must say `from`. Right, but I found no
   way to say "from the program" for a literal text, so both functions give `option[string]`/`string` and allocate.
7. `var members = [a, b]` then `push(mut members, …)`. E0101 "there is no `push` here", E0110 expected `vec[json.member]`,
   found `array[json.member, 4]`. The first message misleads (push exists; the thing is an array); the second explains it.
   GUIDE.md says "`[a, b]` and `[]` where a `vec` is wanted" but not what one gets otherwise. 1 try.
8. `some(d) => d` after `let found = …; match found`. E0212 "lent here", with the fix `match move`. Led right. 1 try.
9. `is_none(x)`. E0101 there is no `is_none` here. There is `is_some` only; wrote `not is_some`. No suggestion given.
10. At most 64 connections: `await nursery[64] n`, from SPEC.md, Nurseries. E0001 "not in 0.3: a nursery of a fixed size, and
    every other check passed". Honest and clear, but SPEC.md describes it as if it were there. Replaced by a channel with
    room for 64 used as a semaphore.
11. That first version took a channel place after `accept`: `await send(taken, true) catch _ { break }`. E0402 "`c` must be
    used up on every path, also when the task is cancelled here". Very good: a real leak, found, with the fix named. Moved
    the send before the accept. I then forgot to give the place back when `accept` fails; nothing found that (nothing
    could: the checker does not know that a channel is a semaphore). Found by reading.
12. `assert x` newline `== y`. E0002 expected an expression, found `==`. Clear enough; my mistake.
13. `"{}"` as a body in a test. E0002 "a `{` in a string starts a value", with both fixes. Very good.
14. Three tests failed because I ended raw texts with a backslash-n and expected a line end. The failure message prints the
    two sides almost alike (one ends in a real line end, the other in the two characters), which took a moment. GUIDE.md
    says raw text has no escapes. No way found to have a raw text and a line end in one literal; the tests compare trimmed
    bodies now.
15. My own typo lost the `u` in the escape that stands for `&` in JSON; a test found it. Not the language.
16. A test of the limit failed: after `spawn` the parent goes on first, so my "first" connection was made second. SPEC.md,
    Turns, says so. A `clock.sleep(ms(10))` fixes the order, on the virtual clock.

Better than expected: the in-memory network and virtual clock in tests: the whole server, with a limit of 1 and timeouts, is
tested in the file in no time and without a port. The linear `net.conn`. The trap message of `/panic` with file and line.

Missing: `serve` with something shared; a lower-casing for more than a to z; `nursery[n]`; a way to catch a trap around
every route without `isolate.run` (Recoverer covers every route, mine covers `/panic` alone).

## go-junit-report (junit/junit.wave)

17. `starts_with(line, "{")`. E0002 a `{` in a string starts a value. Same as 13, clear, with both fixes.
18. Variants `unknown, pass, fail, skip`. E0002 `fail` is a word of the language. Renamed all four.
19. `pattern.pattern` for the type. E0101 called like its module (as 5). `check --fix` changed all 7 at once. Good.
20. Then 13 findings at once, all in one go, which was good:
    - `text.find_last` without `import text`: E0101, with the fix. GUIDE.md names the modules that are "imported and written
      in front" (term, fs, math, ...); `text` is in the SPEC.md list only. Led right.
    - `above = parent_name(above)` with a `str`: E0209 a reference is never reassigned. Right; rewrote it with an index. Missed
      from Go: a view that is narrowed in a loop.
    - E0113 a type needs `derives eq` for `==`. Right.
    - `for c in utf8.chars(s)` with `c.at`, `c.code`: E0117 `u32` has no fields. I had guessed; `explain utf8` says it gives
      `u32`. I missed the byte offset of each character and count it myself.
    - `match env.get("TZ")`: E0119 `get` can fail. GUIDE.md's table says `env.get(name) -> option[string]` and no `fails`.
      `explain env` says `fails env_err`. The guide is wrong or short here; this one cost a look.
    - a temp file and `fs.write ... catch e { discard; fail e }`: E0402 `t` must be used up, also when cancelled. Right; the
      fix names `defer`, which cannot be used here since `persist` moves it. `errdefer` (SPEC.md, Cleanup) is what fits, and
      the message does not name it.
    - E0101 no `unknown` here: a place left over from the renaming. Right.
21. A `while true` with a `none` behind it: E0123 nothing reaches this statement. Right.
22. `remove_at(mut b.errors, i)` while a `let n: str` of an element was there: E0312, with the line that lent it. Very good.
23. First run on a benchmark: trap "1313804304.63 is not a whole number that fits in `i64`; use `floor` or `round` first".
    Excellent message. GUIDE.md says "Convert with `i64(x)`" and "Integers trap on overflow", not that a fraction traps; the
    checker lets it through, so only a run finds it.
24. A test helper taking `slice[str]`: E0201 `str` cannot be a type argument. Used `slice[string]`.
25. Looked for: a way to make or truncate a file for writing. `fs` has `create_temp`+`persist` and `open_append` only; for
    `-out /dev/null` I ask `facts_behind` and append when it is no ordinary file. GUIDE.md shows reading only.
26. Looked for: an option that may be given several times, and long names with one dash, in `flags`. Neither is there.
    `-p` and the dashes are taken care of before `flags.read`.
27. Looked for XML: not in the library; written by hand (CDATA, escapes).
28. `dates.rfc3339_at(m, 0)` writes `+00:00`, Go writes `Z`. Found by running with `TZ=UTC`.
29. Local time needs `/etc/localtime` read by hand with `dates.read_zone`; there is `load_zone(name)` but nothing for "the zone
    of this machine", and nothing for the host name (I read `/proc/sys/kernel/hostname`, Linux only).
30. `term.write` to a full disk returns true; at the end the runtime prints "not all that was printed has arrived: No space
    left on device" and exits 1. Documented ("may show only at a later call"), but a program cannot choose its exit code.

Better than expected: `pattern` has RE2 syntax, so the seven regular expressions were copied over and worked. `json` reader
with `doubled: last_kept`. Speed: 80,000 lines in under 0.1 s. `fmt` and `--fix`. The first version that was accepted gave
the same report as upstream on all the test data tried, but for one trap (23) and the `Z` (28).

Bugs in the compiler: none found.
