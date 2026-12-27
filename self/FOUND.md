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

The same in the code of 2b after its second cut (`hir.wave` to `requirements.wave`):

| Wish | Places | What was written instead |
|---|---|---|
| A function that gives back a literal as `str` | 3 | `-> string needs { alloc }` for the words of an operator, a mode and a wait |
| `for` over a store, and a walk over the parts of a value | 1 and 6 | The contract that no expression is `bad` reads the printed tree; six walks over a type, each written out |

## Two wishes, split

Counted by a script over the code as it is after the second cut of 2b, which reads shapes and not meaning, so take the
numbers as near. The examples were read.

### Names for what a variant carries

| | 2a | 2b |
|---|---|---|
| Lines that match or build a variant by position | 126 | 519 |
| of these, with two or more values | 52 | 187 |
| of these, with two values of one type side by side, where a mix-up compiles | 0 | 36 |

The 36 are mostly the two expressions of `x_binary`, `e_binary`, `x_index` and `x_range`, and the two strings of `to_fn` and
`to_method`, which are a module and a name.

### `is`

Places where a wish about `is` would be used. A plain `if x is p {` is not counted.

| | 2a | 2b |
|---|---|---|
| `a and x is p`, or `x is p and a`: written as an `if` in an `if`, or a flag that is then combined | 13 | 87 |
| Only as a `bool`, no name bound | 5 | 24 |
| The rest: a name is bound and its value taken out | 14 | 19 |

`a and x is p`:

```wave
// self/bodies.wave:326
if c.frames[last].yields is some(t) { if context.is_a(c, t, "maybe") { maybe = some(t) } }
if c.frames[last].yields is some(t) and context.is_a(c, t, "maybe") { maybe = some(t) }

// self/infer.wave:69
if want is some(w) { if is_whole(c, w) { ty = w } }
if want is some(w) and is_whole(c, w) { ty = w }

// self/calls.wave:310, inside `if n == "some" and len(args) == 1 {`
if want is some(w) { if context.is_a(c, w, "maybe") { return some_ref(p, mut c, args[0], w, at) } }
if n == "some" and len(args) == 1 and want is some(w) and context.is_a(c, w, "maybe") { return some_ref(p, mut c, args[0], w, at) }
```

Only as a `bool`:

```wave
// self/through.wave:45
let is_struct = if found.make is mk_struct { true } else { false }
let is_struct = found.make is mk_struct

// self/fit.wave:149
let is_fn = if c.w.kinds.types[ty] is y_fn(_) { true } else { false }
let is_fn = c.w.kinds.types[ty] is y_fn(_)

// self/requirements.wave:30
let is_param = if c.w.kinds.types[ty] is y_param(_) { true } else { false }
let is_param = c.w.kinds.types[ty] is y_param(_)
```

The rest stays as it is under either wish:

```wave
// self/context.wave:154
if c.w.kinds.types[t] is y_named(n, _) { copy n } else { "" }

// self/typedump.wave:337
if other is some(e) { push(mut inside, e) }

// self/bodies.wave:241
if c.w.kinds.types[of] is y_named(n, _) { name = copy n }
```

## Questions about the language

### What an `impl` may be for is not said

SPEC speaks of an `impl` for a type, a generic one too. It says nothing of `fn()` or a type parameter alone. `E0108` is what
both compilers say now; whether that is meant, and whether it is that code, is the owner's to say.

### Wave cannot say where a link leads

`import` must not leave the folder through a link, and one file must not be two modules (`E0903`). No function of `fs`
gives the real path of a file, so `self/` cannot refuse either. A `fs.real_path` would do.

### A file cannot be part of a program

`std.wave` and `std/` are the one source of what the library offers, and `self/` can only read them when it runs, from
`src/` below where it is started. Rust has `include_str!`. A constant that holds a file of the package would do.

### A view of one field holds the whole value

```wave
fn text_at(p: parser, i: i64) -> str from p { p.tree.src[...] }

let word = text_at(p, p.i)
p.i += 1                        // E0312 `p` is held
```

The view is into `p.tree.src`, but `from` names a parameter, so all of `p` is held. A parser is one struct with the source
in it, so no name can be given to a piece of the source; it is written out at each use, or copied. Wanted:
`-> str from p.tree.src`.

### `is` is only the whole condition

```wave
if single and second_bound(p, op) is some(second) { }     // E0110 expected `bool`
```

Written as a `let` of an `if` that gives `none`, then `if x is some(second)`. Wanted: the line above.

### Tables of texts, and texts that live for ever

```wave
const keywords: array[str, 58] = [...]                    // E0201
fn says(w: why) -> str { "..." }                          // E0301 must say `from` which parameter
```

Both work with `string`, since a literal owns nothing, but the types then say something that is not meant.

### Variants carry nothing by name

```wave
s_for(across, vec[bind], expr_id, block_id)
e_quant(bool, name, expr_id, expr_id)                     // which is the range?
```

The tree is full of these, and each walk matches them by position. Wanted: `s_for(how: across, binds: vec[bind], ...)`.

### No walk over a tree

A store cannot be looped over (`E0114`), and nothing visits the parts of a value. "Every part lies in its whole" is checked
by printing the tree and reading the lines back (`dump.nested`). Each later pass writes the whole `match` again:
`dump.wave` is 650 lines. Wanted: at least `for x in store`; better, a way to visit all of one type inside a value.

## Clumsy

- **A view from a map holds the whole struct**, so nothing can be reported while `with x = lookup(w.items, name)` is open:
  `say(mut w, …)` is `E0312`. What is asked for is copied into a `var` first. And `lookup` cannot stand after `if … is`
  (`E0114`), only after `with`.
- **More words of the language** stood in the way in 2a: `all`, `within` and `interface`.
- **`unsaid`** tells of each `pub fn` that changes a `mut` parameter without `changes`: 31 remarks here, all of parser
  functions whose purpose is to change the parser. An error is hard to find among them.
- **Words of the language** cannot be names, also of fields and labels: `fails`, `needs`, `audit`, `derives`, `within`,
  `all`, `any`, `par`, `nursery`. A compiler wants each of these for the part of the tree that is it. The tree says
  `failing`, `needed`, `audited`, `derived`.
- **No numbers of 128 bits.** A literal of Wave may need them, so `wide.wave` does them by hand.
- **`parse_f64` gives `none`** both for what is no number and for `1e999`. The lexer has to know that it saw a number.
- **A `for` cannot be the value of an arm**: `x => for y in z { }` needs braces around it, while `x => if …` does not.

- **`if x is p` holds all of `x` for its block**, also where the pattern binds nothing or only a number:
  `if c.w.kinds.types[t] is y_fn(_) { context.missing(mut c, …) }` is `E0312`. The test is moved into a `let` first.
- **`else` stands behind a call only**: `let a = want else { return }` is `E0120` where `want` is a variable that holds an
  `option`. A function that gives it back is written for this.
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
