# Found while writing a compiler in Wave

The most important first.

## Bugs of the Rust compiler, mended

Each has its own commit and a test.

1. **`check` did not come back** from a function with a contract whose parameter holds a type that no input can be made of,
   deep down. A struct with an id was retried 50 times at every level around it: 0.2 s at two levels, 10 s at three.
   `tests/run/unmade_in_unmade.wave`.
2. **The first file's private types and constants were visible in the files it imports.** `fn open` in `dump.wave` was
   taken for a `type open` of the root: `E0127 the field \`list\` of \`open\` is private to the module \`\``.
   `tests/run/root_names/`.
3. **An `impl` for a function type or a bare type parameter was accepted and its bodies never checked**:
   `impl named for fn() { fn called(x: self) -> i64 { nonsense() } }` passed `check`. Now `E0108`.
   `tests/reject/impl_of_no_type.wave`.
4. **A million nested calls or indexes crashed the parser** with a stack overflow. The limit of 1,000 levels was only seen on
   the way back. `tests/reject/calls_too_deep.wave`, and a test in `tests/programs.rs`.

## Four wishes, counted

The places in the code of part 2a (2,300 lines) where each would have been used.

| Wish | Places | What was written instead |
|---|---|---|
| `is` inside a larger condition, or as a `bool` | 13 | `if x is p { true } else { false }`, a `let` before the `if`, a function of one line, or a `match` that gives `bool`s |
| A function that gives back a literal as `str` | 4 | `-> string needs { alloc }` for the words of `class`, `kind`, `mode` and `fn_kind`. With a `from` it does work, as in `module_of` |
| Names for what a variant carries | 60 | Matched and built by position: `i_impl(_, of, target, fns)`, `y_named(name, args)` |
| `for` over a store, and a walk over the parts of a value | 1 and 3 | `resolved` goes through the map of signatures; `known`, `inside` and `filled` each write the walk over a type again |

The same in the code of 2b after its third cut (`hir.wave` to `closures.wave`, 6,200 lines):

| Wish | Places | What was written instead |
|---|---|---|
| A function that gives back a literal as `str` | 3 | `-> string needs { alloc }` for the words of an operator, a mode and a wait |
| `for` over a store, and a walk over the parts of a value | 2 and 6 | The contract that no expression is `bad` reads the printed tree; what a closure names, each comparison of a clause, and each type and call of a definition for the size limits, is gathered in a list while it is checked, and two sides of a comparison are compared as printed text; six walks over a type, each written out |

## Two wishes, split

Counted by a script over the code as it is after the third cut of 2b, which reads shapes and not meaning, so take the
numbers as near. The examples were read.

### Names for what a variant carries

| | 2a | 2b |
|---|---|---|
| Lines that match or build a variant by position | 132 | 567 |
| of these, with two or more values | 56 | 189 |
| of these, with two values of one type side by side, where a mix-up compiles | 0 | 63 |

The 63 are mostly the two expressions of `x_index`, `x_binary` and `x_range`, the two numbers of `v_range`, and the
two or three strings of `to_fn`, `to_method` and `n_method`, which are a module or an interface and a name.

### `is`

Places where a wish about `is` would be used. A plain `if x is p {` is not counted.

| | 2a | 2b |
|---|---|---|
| `a and x is p`, or `x is p and a`: written as an `if` in an `if`, or a flag that is then combined | 13 | 100 |
| Only as a `bool`, no name bound | 6 | 19 |
| The rest: a name is bound and its value taken out | 14 | 20 |

`a and x is p`:

```wave
// self/bodies.wave:348
if c.frames[last].yields is some(t) { if context.is_a(c, t, "maybe") { maybe = some(t) } }
if c.frames[last].yields is some(t) and context.is_a(c, t, "maybe") { maybe = some(t) }

// self/infer.wave:70
if want is some(w) { if is_whole(c, w) { ty = w } }
if want is some(w) and is_whole(c, w) { ty = w }

// self/calls.wave:311, inside `if n == "some" and len(args) == 1 {`
if want is some(w) { if context.is_a(c, w, "maybe") { return some_ref(p, mut c, args[0], w, at) } }
if n == "some" and len(args) == 1 and want is some(w) and context.is_a(c, w, "maybe") { return some_ref(p, mut c, args[0], w, at) }
```

Only as a `bool`:

```wave
// self/through.wave:47
let is_struct = if found.make is mk_struct { true } else { false }
let is_struct = found.make is mk_struct

// self/handed.wave:104
let named = if c.body.exprs[e].kind is x_fn_name(_) { true } else { false }
let named = c.body.exprs[e].kind is x_fn_name(_)

// self/requirements.wave:30
let is_param = if c.w.kinds.types[ty] is y_param(_) { true } else { false }
let is_param = c.w.kinds.types[ty] is y_param(_)
```

The rest stays as it is under either wish:

```wave
// self/context.wave:173
if c.w.kinds.types[t] is y_named(n, _) { copy n } else { "" }

// self/typedump.wave:337
if other is some(e) { push(mut inside, e) }

// self/bodies.wave:262
if c.w.kinds.types[of] is y_named(n, _) { name = copy n }
```

## Questions about the language

### What an `impl` may be for is not said

SPEC speaks of an `impl` for a type, a generic one too. It says nothing of `fn()` or a type parameter alone. `E0108` is what
both compilers say now; whether that is meant, and whether it is that code, is the owner's to say.

### A file cannot be part of a program

`std.wave` and `std/` are the one source of what the library offers, and `self/` can only read them when it runs, from
`src/` below where it is started. Rust has `include_str!`. A constant that holds a file of the package would do.

### `is` is only the whole condition

```wave
if single and second_bound(p, op) is some(second) { }     // E0110 expected `bool`
```

Written as a `let` of an `if` that gives `none`, then `if x is some(second)`. Wanted: the line above.

### Texts that live for ever

```wave
fn says(w: why) -> str { "..." }                          // E0301 must say `from` which parameter
```

It works with `string`, since a literal owns nothing, but the type then says something that is not meant.

### Variants carry nothing by name

```wave
s_for(across, vec[bind], expr_id, block_id)
e_quant(bool, name, expr_id, expr_id)                     // which is the range?
```

The tree is full of these, and each walk matches them by position. Wanted: `s_for(how: across, binds: vec[bind], ...)`.

### No walk over a tree

`walk.wave` is that walk written once, 100 lines, for `isolates.wave` and for what comes.

A store cannot be looped over (`E0114`), and nothing visits the parts of a value. "Every part lies in its whole" is checked
by printing the tree and reading the lines back (`dump.nested`). Each later pass writes the whole `match` again:
`dump.wave` is 650 lines. Wanted: at least `for x in store`; better, a way to visit all of one type inside a value.

## Clumsy

- **Words of the language, in the walk of ownership**: `access`, `all`, `changes`, `fails` and `nursery`, each the obvious
  name of a field or a type there. About 40 places were renamed after they were written.
- **`is` again**: `let gone = state.moved[i] is some(_)` is not accepted, so 30 places say `is_some` or need an `if`. A test
  of a variant that is not an option has no such function and takes three lines.
- **The state of a walk is one struct that is passed `mut`, and the tree beside it**, so that the tree is lent while the
  state changes. With the tree inside the struct every look at a node would need a copy. It costs one more argument in
  about 45 functions.
- **A table of texts cannot be handed to a function**: `slice[str]` is `E0201`, so the five lists of effects in
  `fits.wave` are one table of `row[str]`, with the place in each row. Five parameters became one column, about 10 lines
  more. A generic struct was needed for that, since a struct with a `str` in it is not `copy`.
- **More words of the language** stood in the way again: `nursery`, `changes`, `within` and `all`, each a name that a
  compiler wants for that very thing. About 12 names were changed.
- **A view from a map holds the whole struct**, so nothing can be reported while `with x = lookup(w.items, name)` is open:
  `say(mut w, …)` is `E0312`. What is asked for is copied into a `var` first. And `lookup` cannot stand after `if … is`
  (`E0114`), only after `with`.
- **More words of the language** stood in the way in 2a: `all`, `within` and `interface`.
- **Words of the language** cannot be names, also of fields and labels: `fails`, `needs`, `audit`, `derives`, `within`,
  `all`, `any`, `par`, `nursery`. A compiler wants each of these for the part of the tree that is it. The tree says
  `failing`, `needed`, `audited`, `derived`.
- **No numbers of 128 bits.** A literal of Wave may need them, so `wide.wave` does them by hand.
- **`parse_f64` gives `none`** both for what is no number and for `1e999`. The lexer has to know that it saw a number.
- **A `for` cannot be the value of an arm**: `x => for y in z { }` needs braces around it, while `x => if …` does not.

- **`if x is p` holds all of `x` for its block**, also where the pattern binds nothing or only a number:
  `if c.w.kinds.types[t] is y_fn(_) { context.missing(mut c, …) }` is `E0312`. The test is moved into a `let` first.
- **`else` stood behind a call only**: `let a = want else { return }` was `E0120` where `want` is a variable that holds an
  `option`, so a function that gave it back was written. The rule has changed since, see below.
- **A module may not be called like one that is there.** The checker's files of statements, expressions and patterns have
  the names of the parser's in mind and are `bodies`, `infer` and `matches`. Nothing warns where a file is written over.
- **More words of the language** in 2b: `changes`, `requires`, `ensures`, `traps`, `example`, `test`.

- **`split` gives pieces that can only be looped over**: the second part of `g.method` is had by `collect` first.
- **A value from a map** is taken out by `with` into a `var` of `option`. A function is written for it (`solving.found_in`).

## Slow

Nothing that was measured: see `README.md`.

## What went well

The contract trials of `check` found missing preconditions in `cursor.since`, `lex.read` and `literal.character` before
any file was read. After the first compile, the tokens, trees and layouts of all files were equal to those of the Rust
compiler.

## Constants: where the two count differently

`self/` computes constants over its typed tree, with the limits of the Rust compiler where it counts the same thing. It
does not count everything the same, so **a constant that lies between the two limits is accepted by one and refused by
the other**. No program of the repository does, except the ones that are made to never end, which both refuse.

| Limit | Rust | `self/` |
|---|---|---|
| Steps, 50,000,000 | One for each expression, and more for what grows with a value | One for each expression and statement, and one for each value made or copied |
| Calls, 10,000 with the constants | `calls` in `wave.toml` of the program changes it | Always 10,000 |
| Frames of those calls | 1 GiB | Not counted |
| Memory | 512 MiB, or `WAVE_MEMORY` | 8,000,000 values held by locals; what is between is not counted |
| Nesting of expressions across calls | Not counted | 40,000, past which the constant is unbuilt, not refused |

Not computed there, each marked unbuilt with a reason: numbers of C types; calls of methods and of the library beyond
`array.filled`, `len`, `bytes`, `min` and `max`; `old`; a sum in a contract that leaves its type, since Rust has 128
bits there; texts with values in them; slices, closures, `with`, `catch`, `dyn` and nurseries; `match mut`.

## Found while writing the evaluator

- **A bug of the Rust compiler, mended.** A constant was computed when it was first read, on top of the reader's calls.
  `const deepest: i64 = down(9998)` passed `check`, and `run` then trapped where `main` read it, though the value is
  said to lie in the program. `tests/run/const_edges.wave` holds it.
- **Calls do not bound a recursion.** An interpreter in Wave stands on Wave's own 10,000 calls, and one interpreted call
  takes several. It needs `calls` in a `wave.toml`, and it still needed a count of its own for how deeply it is nested:
  40 brackets around a recursive call trapped `self/` before the 10,000th call. Nothing in Wave tells a program how much
  of its stack is left, so that count is a guess with a margin.
- **A dump that has no ownership check computes what must not be computed.** The Rust dump first ran its interpreter on
  a constant that moves a value twice, and it panicked. So the dump now runs that check before it computes.

## `else` behind a value

The rule that came with the second join took away a workaround: `else` now stands behind anything that gives an option.
A helper that existed only to be a call, `context.opt`, is gone. Where the option is only lent, `copy` stands in front.
