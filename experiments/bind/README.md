# How much of a C header can `wave bind` draft?

A prototype for 0.4, on zlib 1.2.12 and SQLite 3.54.0 from Apple's SDK and SDL 3.4.16. Run on a Mac, after `cargo build`.

| File | What it is |
|---|---|
| `bind.py` | Reads a header through Clang's syntax tree and drafts Wave. What the header does not say becomes `undecided`, a type that does not exist, so the draft does not check until somebody answered |
| `against.py` | Has Clang compare the declarations and structs of a Wave file with the real header. It reads the Wave text only |
| `count.py`, `count.out` | Drafts all three, checks them, plants six mistakes that Clang has to see, and counts |
| `words/` | A program on SQLite made from a draft: counts words in a database. `glue.c` is what Wave had no words for then. `examples/sqlite` does the same without any C |

```
mkdir /tmp/bind && python3 experiments/bind/count.py /tmp/bind
experiments/bind/words/run.sh /tmp/bind
```

| Functions | zlib | SQLite | SDL |
|---|---|---|---|
| All | 81 | 291 | 1,246 |
| Done with nothing by hand | 23 | 112 | 550 |
| A person has to decide something | 20 | 99 | 518 |
| Not in Wave today | 38 | 80 | 178 |

What the numbers do not show:

- "Done" means that the call is described rightly. It does not mean that it is safe: 435 of those 685 functions take a pointer to an opaque type, and nothing says which of them ends it. In `words.wave`, finalizing a statement twice passes `check` and crashes in SQLite. Since then `linear extern struct {}` says it, and `examples/sqlite` cannot do that.
- The two sets of answers that `count.py` fills in only show that every answer can be written and agrees with the header. Nobody decided whether they are right.
- A header is read for one target. `against.py --target x86_64-windows-gnu` refuses 59 SDL functions of a draft made on a Mac, 54 of them because `size_t` is no `unsigned long` there. For Linux it refuses none on x64.
- That a function may wait is not asked. The header never says so, and a wrong answer stalls a program but does not break it.
- A macro that only says it is defined is not counted, and neither is `SDL_oldnames.h`, which renames.
