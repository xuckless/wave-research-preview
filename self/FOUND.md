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
3. **A million nested calls or indexes crashed the parser** with a stack overflow. The limit of 1,000 levels was only seen on
   the way back. `tests/reject/calls_too_deep.wave`, and a test in `tests/programs.rs`.

## Questions about the language

### Files may not import each other

```
E0901 these modules import each other in a circle: `d` imports `e` imports `d`
```

A statement holds expressions, an expression holds blocks and patterns, and a pattern of text holds expressions. So all of
them are one file, `body.wave`, of near 700 lines, and every later pass over the tree will be as large. Wanted: files of one
package may import each other, or one module may be written in several files.

### A view of one field holds the whole value

```wave
fn text_at(p: parser, i: i64) -> str from p { p.tree.src[...] }

let word = text_at(p, p.i)
p.i += 1                        // E0312 `p` is held
```

The view is into `p.tree.src`, but `from` names a parameter, so all of `p` is held. A parser is one struct with the source
in it, so no name can be given to a piece of the source; it is written out at each use, or copied. Wanted:
`-> str from p.tree.src`.

### 10,000 calls against 1,000 levels

Translated as it stands, the Rust parser, with a function for each level of precedence, would take some 20 calls for one
`(` and could not reach the 1,000 levels that the language allows. `body.wave` climbs precedence in one function, about 5 calls a level. Every
later pass that walks the tree has the same budget, and nothing says so before it traps on someone's file. The Rust compiler
takes a stack of 4 GiB. Wanted: a program can say how deep its stack may be.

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

- **`audit` clauses cannot be switched on for a program.** `--tests` runs tests in place of `main`, and a test has no real
  files. So `self verify` calls the predicates by hand. Wanted: `wave build --audit`.
- **`unsaid`** tells of each `pub fn` that changes a `mut` parameter without `changes`: 31 remarks here, all of parser
  functions whose purpose is to change the parser. An error is hard to find among them.
- **Words of the language** cannot be names, also of fields and labels: `fails`, `needs`, `audit`, `derives`, `within`,
  `all`, `any`, `par`, `nursery`. A compiler wants each of these for the part of the tree that is it. The tree says
  `failing`, `needed`, `audited`, `derived`.
- **No numbers of 128 bits.** A literal of Wave may need them, so `wide.wave` does them by hand.
- **`parse_f64` gives `none`** both for what is no number and for `1e999`. The lexer has to know that it saw a number.
- **A `for` cannot be the value of an arm**: `x => for y in z { }` needs braces around it, while `x => if …` does not.

## Slow

Nothing that was measured: see `README.md`.

## What went well

The contract trials of `check` found missing preconditions in `cursor.since`, `lex.read` and `literal.character` before
any file was read. After the first compile, the tokens, trees and layouts of all files were equal to those of the Rust
compiler.
