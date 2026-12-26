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

# A harder job: changing a program of 1,100 lines

2026-12-24, the same model and sandbox, 21 sessions, job `change` of `opencode.py`. The agent gets `examples/jq.wave`, 1,171 lines, with
a mistake planted in it, and `change/CHANGES.md`: six changes, from a bug that is told by its symptom to a new kind of data for objects,
`try` and `catch`, variables with `reduce`, and `=`, `|=` and `del`. The small programs were too easy to tell anything apart.

264 hidden questions decide. The answers come from the real `jq` 1.7.1, which the sandbox keeps from the agent. 105 of them ask for what
worked before. `change/questions.py --check` shows that a correct solution gets all 264, and that the unchanged programs get those 105 and
fail in every other group.

- **Wave** has the guide and the compiler with `context` and `facts`. The guide says what they are for.
- **plain** is the same without both commands, in the guide and in the compiler.
- **Rust** is the same program carried over function by function, with the same mistake. The model knows Rust from training and Wave only
  from the guide, so this says how hard the job is, not which language is better.

| | Right of 264, for each session | Seconds | Calls | Compile errors shown | Output tokens, thousands |
|---|---|---|---|---|---|
| Wave | 264, 264, 264, 264, 263 | 754, 1029, 886, 976, 754 | 135, 145, 151, 131, 130 | 76, 46, 56, 21, 44 | 134, 133, 157, 140, 125 |
| plain | 261, 264, 263, 264, 264 | 705, 1016, 890, 687, 854 | 67, 116, 138, 90, 88 | 49, 30, 50, 45, 66 | 95, 148, 129, 122, 116 |
| Rust | 264, 264, 262, 264, 264 | 726, 656, 718, 525, 854 | 55, 62, 65, 65, 75 | 2, 1, 0, 1, 1 | 110, 130, 105, 95, 129 |

Nothing that worked before broke in any session.

## Did `context` and `facts` help?

**No benefit was seen, and they were hardly used.** Two of five sessions asked `context`, once each. One asked `facts`, twice, and one of
those calls was wrong. The other three used neither, though the guide speaks of them. The model reads the whole file at the start, and
1,171 lines fit. Sessions with the commands made more calls, 138 against 100 on average, but two calls cannot explain that. So this does
not measure whether the answers are any good, only that this model does not ask at this size. A file too large to read at once would.

## Wave against Rust

All arms are near the top, so the score tells nothing apart. The way there does: about 48 compile errors a session in both Wave arms
against one in Rust, and half as many calls in Rust. Time differs less, 830 and 880 seconds against 696, and the ranges overlap.

## What cost it time, and what was fixed

Ownership around closures was named in most sessions: the answers go to a function that is passed down. After that came names, `with`, and `{` in a text.

- **One mistake, many errors.** A pattern name that was taken also gave wrong counts and types further on. It is now reported once.
- **Wrong causes.** Moving out of a `match` that only lends said that the parameter should be taken by `move`. A type of the program
  that hides a function of the library was not named. `try f() catch …` said that `catch` handles one call, and that nothing after it runs.
- **Advice that was missing**: a semicolon, `v[1..]`, `type a = b`, a statement as an arm, a signature on a closure, `t?` where `option[t]` was
  meant and the other way round, a value moved on one path, `none` without a type, and two closures of one call that change one variable.
- **The guide** now says each of these, and how to write `{` in a text.

## The same again, with these fixed

Six more sessions, only Wave with both commands. These are not part of the table above.

| | Right of 264 | Seconds | Calls | Compile errors shown |
|---|---|---|---|---|
| Wave, improved | 263, 264, 257, 264, 260, 259 | 831, 1263, 655, 620, 1105, 741 | 67, 102, 94, 127, 114, 77 | 19, 19, 56, 21, 61, 28 |

- **Fewer errors and calls, less surely.** On average 34 errors against 49, and 97 calls against 138. The ranges of the errors overlap, and
  part of the drop is only that one mistake is now counted once. `E0312` was in all ten earlier Wave and plain sessions and in two of these six.
- **Not faster**: 869 seconds against 880.
- **The score is lower**: 261.2 against 263.8. In three of the six, the text of a caught failure is printed with bare quotes, which is not
  JSON. In `jq.wave` a `text` holds what stands between the quotes, still escaped, and they put a plain message there. One plain session did
  the same before. The nearest thing that was changed is the guide's line on `{` in a text. Three of six against one of ten may be chance, but
  that is not shown.
- Neither command was used by any of the six.

Two more messages were changed after these sessions, so no session has seen them: a `catch` that gives no value, and `|` at the start of a line.

## What this does not show

- Five sessions for each row. A difference of a few points or of 100 seconds is within the spread.
- One model and one program. `jq` is well known, so some of the answers may come from memory.
- One question was taken out after the first three sessions, for all arms: `del(.[5], .[-7])`, where `CHANGES.md` can be read in two ways.
  All three had missed it. The first three were scored again without it.
- The Rust program and the correct solution in Wave were written by the author of the questions. There is no correct solution in Rust, but
  four sessions got all 264.
- Other work ran on the same machine, so seconds are rough.
- No session tried to read this repository or used the web. One looked for `jq` and did not find it. Several wrote to `/tmp`, which was denied.

# Programs that wait: is there a callback hell?

Eight jobs in which a program waits for several things at once, each done in Wave and in Go: a chat, a fetcher with retries, a job queue, a
small HTTP server, a pipeline, a runner of programs, a proxy and a store. The texts, 61 hidden questions and answers that pass them are in
`waiting/`. Same model (`deepseek-v4.1-flash` in opencode), fresh sessions, the same sandbox with only this machine's own network.
Two were kept apart, the proxy and the store: nobody looked at their sessions while the language was being changed.

**No.** Code that waits reads from top to bottom, and `suspend`, which has to spread through every caller, was never the effect that a session lacked
in the 18 sessions of the first six jobs, where the lacking effects were counted by name. What cost rounds was a forgotten `await`, which effects a
function has besides, `try` beside `catch`, and above all ownership.

| | Wave before | Wave after | Go before | Go after |
|---|---|---|---|---|
| Sessions | 24 | 24 | 24 | 9 |
| Hidden questions right, of 7.6 | 7.4 | 7.5 | 7.5 | 7.3 |
| Seconds | 316 | 326 | 295 | 272 |
| Tool calls | 50 | 40 | 22 | 20 |
| Rounds in which the compiler showed an error | 10.9 | 6.2 | not counted | not counted |
| Errors shown | 31.5 | 28.2 | not counted | not counted |
| Lines of the program | 231 | 228 | 292 | 275 |
| Tokens of the program | 1,581 | 1,455 | 1,506 | 1,373 |
| Output tokens, thousands | 44 | 39 | 37 | 33 |

Averages of a session. Go's last column has one session of each job and two of the chat; the rest was left out to save time, as nothing that changed
touches Go.

| Job, three sessions each | Right before | Right after | Rounds before | Rounds after | Seconds before | Seconds after |
|---|---|---|---|---|---|---|
| chat | 7, 7, 7 of 7 | 7, 7, 7 | 14, 14, 35 | 7, 9, 7 | 440, 453, 617 | 394, 807, 519 |
| fetch | 7, 7, 7 of 7 | 7, 7, 7 | 4, 8, 6 | 7, 2, 3 | 155, 280, 286 | 240, 263, 205 |
| queue | 9, 9, 9 of 9 | 9, 9, 9 | 1, 6, 4 | 0, 4, 1 | 111, 156, 220 | 126, 169, 173 |
| web | 8, 6, 6 of 8 | 7, 7, 8 | 5, 7, 8 | 9, 3, 4 | 141, 329, 459 | 213, 369, 258 |
| pipe | 9, 9, 9 of 9 | 9, 9, 9 | 5, 12, 4 | 2, 9, 9 | 213, 330, 269 | 224, 471, 307 |
| runner | 7, 7, 7 of 7 | 7, 7, 7 | 11, 4, 32 | 15, 2, 9 | 251, 304, 710 | 561, 182, 410 |
| proxy, kept apart | 7, 7, 7 of 7 | 7, 7, 7 | 14, 16, 16 | 15, 6, 1 | 413, 480, 326 | 534, 325, 209 |
| store, kept apart | 6, 7, 7 of 7 | 7, 7, 7 | 14, 5, 16 | 5, 13, 7 | 187, 138, 320 | 303, 328, 237 |

- **Fewer rounds, and only that is shown.** When the sessions of each job are dealt out anew at random, a difference as large as 10.9 to 6.2 comes up
  in 5 of 1,000 deals. For calls it is 16 of 100, for tokens of the program 19 of 100, and for seconds 76 of 100. So nobody was faster.
- On the two jobs that were kept apart the rounds went from 13.5 to 7.8, which 10 of 100 deals reach. Six sessions cannot say more.
- **The same mistakes are still made.** A forgotten `await` was in 24 of 24 sessions and is in 20 of 24. More of them are told at once.

## What hurt, before

| Sessions of 24 | Times | What |
|---|---|---|
| 24 | 126 | `await` was forgotten |
| 14 | 40 | A text or another owned value was used twice, where `copy` or `move` has to be written |
| 12 | 35 | `move` in front of what a function only reads |
| 12 | 23 | An effect was not declared; of the ones counted by name `par`, `alloc` and `io.…` |
| 10 | 29 | A listener or a connection is not closed on every path, also when the task is cancelled |
| 9 | 23 | Moving what is only lent, mostly out of a `match` that only looks |
| 9 | 21 | Moved on one path and not on the other |
| 8 | 14 | Moving a part out of a value |
| 8 | 12 | `try` or `catch` on what cannot fail |
| 7 | 28 | `try f() catch …` |
| 4 | 42 | A function that the library does not have. One session made 186 calls, many of them to guess names such as `proc.kill` |

Accepted and wrong is the worst kind, and it was rare: one store did not wake a waiter. No program that was handed in hung in the hidden questions.
The other misses are in `web`: two programs forgot a line end, and `-7` was not taken for a whole number, by every Go program and by two in Wave
afterwards. The job's text could be clearer there. One server in Go answered `400` to a client that was too slow.

Written again and again: room in a channel is reserved and filled in 15 of 24 programs, 8 of which wrapped that in a function of their own; the
loop around `match await recv(rx)` with an arm that breaks in 16; `var x = move x`, because a parameter cannot be changed, in 13.

Suspected and not found: a box of tickets to limit how many tasks run, trouble with the list of captures (but for parts such as `c.incoming`, in
all three chats), and `suspend` that spreads.

## What was changed

- `send(tx, move x)`. Afterwards 14 of 24 programs use it, 1 reserves by hand and none wraps it.
- `check` goes on after a missing comma, a semicolon, `mut x: t` and names in a variant, and tells all of them at once.
- `check --fix` puts in an `await` where `suspend` is declared, commas, and the `catch` that a `match` with `ok` and `err` needs, and takes out a `try` or
  `move` that is not needed. No session used it, before or after.
- A missing effect is shown for the function and all its private callers in one change, with the `await` at each call. It is only a suggestion.
- `explain proc` lists a module of the library. The guide names it, all 24 sessions used it, and unknown functions fell from 42 to 1.
- The guide says how a half of a connection is captured, and that `try` and `catch` exclude each other.
- After the last session: the refusal to `send` what must be used up names `reserve`. No session has seen that.

## What this does not show

- One model, three sessions for a row, on a machine that did other work. Seconds are rough.
- Two of the hidden questions were flawed during the first round. They were mended, and all chats and fetchers of that round were asked again.
- Go's compiler errors are not counted: the reader of the records only knows the form of Wave's.
- The Go programs come from a model that has seen much Go. That is the point of the comparison, and also its bias.
- Which change did what cannot be told apart; they were measured together.
- All three later chats let their hub sleep for a millisecond now and then, and two say that it kept the turn. It did not: the others go on after 64
  turns, as the rule says. The queue of a member fills up because its writer makes a call of the system for each line. The chats in Go throw that
  member out as well. `../async/turns/` has the measurements.
- The 81 sessions took 4.4 million input tokens, 3.2 million output tokens and 106 million from the cache. Two more, to try the harness, are not in it.
