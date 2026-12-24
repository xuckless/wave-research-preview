# Can an agent that has never seen Wave write a real program in it?

One run, 2026-12-24. `claude-haiku-5-5` got a folder with `GUIDE.md`, `TASK.md` and the compiler, and nothing else: no `SPEC.md`,
no examples, no `examples/jq.wave`. It may have been shown `AGENTS.md`, which has commands and a map but no syntax. It could have looked outside the folder, and its record of commands shows that it did not.
Its program is `haiku.wave`, unchanged. `score.py` asks it questions it had not seen, and compares with the real `jq`.

| | |
|---|---|
| Hidden questions answered as `jq` does | 81 of 81 |
| Time in all | 6 minutes |
| Program | 867 lines |
| Runs of the compiler | 55, of which 35 on the program itself |
| Errors in the program on the way | 82 |
| Rounds from the first full draft to a clean check | 8, in 48 seconds |

There were 82 questions at first. The last one expected an empty file to be accepted, as `jq` does, while the task says that
malformed JSON is refused. The program refused it, and the question was wrong, so it was removed.

## Which errors

| Code | Times | What |
|---|---|---|
| `E0212` | 35 | A `move` was missing |
| `E0119` | 20 | A `try` was missing |
| `E0002` | 8 | Syntax: `{` in texts, `and` as a name, a `for` as the arm of a `match` |
| Others | 19 | |

57 of them came at once, in the first draft that parsed, and were gone 31 seconds later. Not one was `E0312`, the hold rule,
which is the part of the language expected to be hardest. Views were returned from a function and copied when kept, as the
guide says.

## What it found in the language

- **A mistake in the checker.** `match lookup(m, k) { some(v) => …, none => … }` was accepted, then the interpreter stopped with an
  internal error and Clang refused the C. Only `with … else` may open what `lookup` lends. The same was true of `_ =`, `copy` and an
  argument of a generic function. All four are now refused with `E0114`, which says what to write.
- **Messages that named the wrong cause**, now changed: a quote inside `{ }`, `\}`, a word of the language used as a name,
  `string.new()` and `math.abs`.
- **Gaps in the guide**, now filled: building a value takes what it is given, `""` is the empty text, `lookup` needs `with`.

Not changed: input nested 200,000 deep stops its program with a trap. The guide does not say that the stack has a limit.

## What this does not show

One run of one agent on one task, so no rate can be read from it. `jq` is well known, and so is how to write one. No other language
was tried under the same conditions, so it does not say that Wave is easier than Rust or Go. The guide was written by the
author of `examples/jq.wave`, who knew what the task needs, though it has no parser in it.

# The same with DeepSeek, in Wave, Go and Rust

2026-12-24, `deepseek-v4.1-flash` through the OpenCode command line, 24 sessions, by `opencode.py`. Each ran in a folder that hides
this repository and the rest of the home folder. It could reach the web and was told not to; no record shows a try. For Wave it had
`GUIDE.md`. For Go and Rust it had what it learned in training.

- **jq**: `TASK.md`, 81 hidden questions.
- **five**: writes the five small programs of `small/tasks.py`. A program counts if every hidden question about it is right.
- **fix**: the five programs with one mistake planted in each. It is told that there is one, and not what goes wrong.

| Job | Language | Right, for each session | Seconds |
|---|---|---|---|
| jq | Go | 81, 81 of 81 | 364, 510 |
| | Rust | 81, 81 | 235, 217 |
| | Wave, first compiler | 81, **77** | 310, 420 |
| | Wave, improved compiler | 81, 81, 81 | 453, 461, 328 |
| five | Go | 5, 5 of 5 | 80, 36 |
| | Rust | 5, 5 | 157, 77 |
| | Wave, first compiler | 5, **4** | 85, 102 |
| | Wave, improved compiler | 5, 5, 5 | 134, 85, 79 |
| fix | Go | 5, 5 of 5 | 22, 17 |
| | Rust | 5, 5 | 20, 16 |
| | Wave, first compiler | 5, 5 | 26, 26 |

One question was taken out afterwards, for all three languages: whether an empty ledger is malformed, which the task did not say.

## What the two misses were

- **five, `brackets`: a message of the compiler was to blame.** `pop(mut stack)` as the last statement of a block said "expected
  `vec[unit]`, found `vec[opener]`", where it should say that nothing uses the value. The agent gave up on `pop`, kept a count
  instead, and read old entries. The message is fixed.
- **jq, `map`: the program's own mistake.** It gave each result on its own line instead of one list.

## What it says cost it time

In nearly every Wave session: when to write `move` and when `copy`. `let s = args[1]` was refused in most of them. After that: a quote or
a brace inside a text, `lookup` opening only with `with … else`, and `words`, which can only be looped over.

## Before that: a much smaller model

`qwen2.5-coder-7b`, run locally by `small/run.py`, stopped after 66 of 180 tries. In Go it wrote 2 of its first 10 programs, in Wave
none, and none of those compiled. Most stopped at the syntax, with tuples and `let mut`. Both now get a message of their own, and
every `let mut` is reported at once.

## What this does not show

Two or three sessions for each row, so the improved compiler may only have been lucky. The jobs are too easy to tell the languages apart:
nearly everything is right in all three. Times vary by half between equal sessions. Errors on the way were counted only for Wave, so
they are not compared.
