# Six changes to `q`

`{file}` is a small version of the `jq` tool, about 1,100 lines, and it is in use. It is built with `{build}` and
run as `./q -c QUERY FILE`. Its own tests run with `{test}`.

Make the six changes below in `{file}`. All of them must work together in the end, and what works today must go on working,
except where a change says otherwise. Add tests for what you change. Where nothing is said here, do as `jq` 1.7 does. The program
must never crash.

## 1. Prices are compared wrongly

A user writes: "`map(select(.price < 0.1))` leaves out the item that costs 0.05." Find the reason and remove it.

## 2. Large objects are slow

A file holds an object with 80,000 members under `prices`, and 80,000 of their names in a list under `names`.
`[.prices[.names[]]] | length` takes half a minute. It must take less than two seconds. Members still print in the order in
which they came.

## 3. One bad value should not stop the rest

A file may hold several JSON values, one after the other. When a query refuses one of them, the program stops today. From now on it
prints the message to standard error and goes on with the next value. The exit code is 5 at the end if any value was
refused. What was printed for a value before it was refused stays. JSON that is malformed still stops the program at
once, with exit code 5.

## 4. Failures that a query can raise and handle

| Query | Gives |
|---|---|
| `error(f)` | Fails with the result of `f`, which may be any JSON value. `error` alone is `error(.)` |
| `try f catch g` | The results of `f`. If `f` fails, those it gave before, and then the results of `g`, whose input is the value that the failure carries. For a failure of the program itself, such as `.a` of a number, that is its message, as a text |
| `try f` | The same, with nothing in place of `g` |
| `f?` | The same as `try f`: `.a?`, `.items[]?`, `.a.b?.c` |

`f` and `g` here are single terms with what is attached to them, such as `.a.b[0]`, `error("x")` or `(.a | .b)`. A `try` handles only what goes
wrong inside its `f`, and nothing that goes wrong later: `(try .a catch 0) | error("x")` fails.

## 5. Variables

| Query | Gives |
|---|---|
| `f as $x \| g` | The results of `g` for each result of `f`, which `$x` stands for in `g`. `g` has the same input as `f`, and reaches as far as it can: to the end, or to the bracket that closes around it. `f` is a single term |
| `reduce f as $x (init; g)` | Starts with `init`. For each result of `f`, `g` turns what there is so far, its input, into the next. The result is what there is at the end |
| `{$x}` | The same as `{x: $x}` |

An inner variable hides an outer one of the same name, only where it is in reach. A variable that is not known is a mistake in the query: exit code 3, and
nothing is printed to standard output.

## 6. Changing a value

| Query | Gives |
|---|---|
| `p = f` | The input, with each place that `p` leads to set to the result of `f`. The input of `f` is the whole input. One result for each result of `f` |
| `p \|= f` | Each place set to the first result of `f`, whose input is what stood there |
| `p += f`, `-=`, `*=`, `/=` | Each place set to what stood there, plus the result of `f`, and so on. The input of `f` is the whole input |
| `del(p)` | The input without the places that `p` leads to |

A place `p` is `.`, `.a`, `.[0]`, `.[f]`, `.[]`, `select(f)`, or some of them joined with `|`, with `,`, by attaching, or in brackets:
`(.a, .b[0]).c`, `(.[] | select(.n > 1)).n`. Anything else in place of `p`, such as `1` or `.a + 1`, is refused when it runs.

- What is missing is made: `.a.b = 1` on `null` gives `{"a":{"b":1}}`, and `.[2] = 1` on `[0]` gives `[0,null,1]`. A position before the
  start of a list is refused.
- `del` finds all places first and then removes them: `del(.[0, 1])` on `[1,2,3]` gives `[3]`. It ignores what is not there.
- These operators bind more tightly than `,` and less tightly than `or`. `.a = .b = 1` has no meaning and is refused.
