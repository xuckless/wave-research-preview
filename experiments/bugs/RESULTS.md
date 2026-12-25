# Real bugs, written again in Wave

Each folder holds one documented bug: `bug.c` shows the pattern going wrong in C, `bug.wave` is the same mistake as a
programmer would write it in Wave, `bug_*.wave` are other ways to make it, and `fixed.wave` is the correct version.
`python3 run.py` runs all 106 programs and checks each against its expected outcome. `run.out` is its output, taken
with the Wave of the commit that last changed it, on an Apple M2 Pro with Apple Clang 21.

The first run, at commit 68562bf, had 101 programs. Five of its proposals have been carried out since, and "What changed"
says what each one did. The rest of this file describes the state now.

## Summary

Each bug is counted once, by what happens to its natural Wave version, `bug.wave`.

| Class | Bugs | Which |
|---|---|---|
| Refused by the compiler | 6 | double free, pointer kept across a reallocation, uninitialised memory, null dereference, Dirty COW, goto fail |
| Stops at run time (trap) | 8 | Heartbleed, Baron Samedit, libwebp, Binder, stale handle, Stagefright, deep recursion, deadlock between tasks |
| Visible in the signature only | 2 | Log4Shell, xz backdoor |
| Survives | 4 | logic race across `await`, symlink TOCTOU, path traversal, timing leak |
| Cannot be tested yet | 1 | regreSSHion (interrupts 0.5) |

By variant, the 85 Wave programs split into 23 refused, 17 traps, 4 visible in a signature, 17 that survive, 2
refused only because their feature comes in a later version, and 22 fixed versions that are accepted. At first 80 split
into 19, 15, 3, 14, 8 and 21. Two that survived are refused now, four that survive were added, one waited for `net`, two for `par for` and atomics, and one for `proc`.

A trap is not prevention. It turns a memory-corruption bug into a crash, which is still a denial of service. In 0.2 a
trap ends the whole process. Isolates, which would limit a trap to one request, come in 0.5.

These programs found no hole in memory safety, and there was one. Two of them, `await_race/bug_owner.wave` and
`await_race/fixed.wave`, wrote `match move r` where `r` was only lent. The checker accepted it, and a compiled program
that does so frees memory twice. They were run by the interpreter alone, which does not notice. It was found when tasks
were first compiled, and is refused now (`E0213`). Otherwise no accepted program written only in Wave broke memory
safety under `--sanitize`, the compiler did not crash, and the interpreted and compiled runs stopped the same way and printed the same in every case. The one
memory error in a compiled Wave program comes through C (`heartbleed/bug_ffi_weak.wave`, below).

## What changed

Tasks run since the first run. The deadlocks and the races across `await`, which could only be checked
then, are now run, in a fixed order of tasks.

| Before | Now | What stays |
|---|---|---|
| `heartbleed/bug_ffi_vacuous.wave` bound `memcpy` with `len(from) >= 0`. It passed `E0802` and read past the record | Refused: E0802, and E0601 for a clause that is always true | A clause that asks for too little (`bug_ffi_weak.wave`) |
| E0115 offered `_ = ` as the fix for a forgotten `bool`. An agent that takes it ends at `goto_fail/bug_discarded.wave` | No edit is offered for a `bool`, an `option`, a `result` or what C gives back. The hint says to test it, and names `_ =` last | `_ = check()` written by hand is accepted, as it was |
| `goto_fail/bug_swallowed.wave`, an empty `catch e { }`, passed in silence | Refused: E0115 | `catch _ { }` (`bug_ignored_failure.wave`), and a block that does something and never looks at `e` |
| `toctou_symlink` and `path_traversal` had no correct version in the library: one avoided the shared folder, the other checked the name by hand | `fs.open_under(root, name)`, which both fixed versions use | `fs.open` with a built path does what it did, so both `bug.wave` still survive |
| `timing_leak/fixed.wave` had its own loop, which nothing kept the optimiser from cutting short | `same_bytes(a, b)` | A loop of one's own that stops early leaks as before |

## Table

"Rust" is safe Rust: "tried" means I compiled and ran it, and "sure" means I did not run it but the result is not in
doubt.

| Bug | CVE, year | The real mistake | What Wave does | What stays possible | Rust |
|---|---|---|---|---|---|
| [Heartbleed](https://openssl-library.org/news/secadv/20140407.txt) | CVE-2014-0160, 2014, exploited (CISA KEV) | Heartbeat length taken from the record, `memcpy` reads past it (CWE-125) | Trap: `3..1003 is outside a length of 7` | A reused buffer sends the last user's bytes; a C binding whose `requires` asks for too little overflows in C | Panics (tried) |
| [Baron Samedit](https://www.qualys.com/2021/01/26/cve-2021-3156/baron-samedit-heap-based-overflow-sudo.txt) | CVE-2021-3156, 2021, exploited (KEV) | A final backslash skips the terminator, the copy runs past a heap buffer | Trap: index, or `push` on a full `buf` | Nothing found | Panics (sure) |
| [libwebp](https://blog.isosceles.com/the-webp-0day/) | CVE-2023-4863, 2023, exploited (KEV) | Invalid Huffman code lengths fill past a table sized for valid ones (CWE-787) | Trap: index 256 of 256 | With a growing table: no trap, a wrong table and wrong output | Panics (sure) |
| [Binder](https://projectzero.google/2019/11/bad-binder-android-in-wild-exploit.html) | CVE-2019-2215, 2019, exploited (KEV) | Thread freed while epoll still points into it (CWE-416) | Trap: stale handle; a stored reference or a removal under a `with` is refused (E0201, E0312) | Nothing found | Not compared |
| [WhatsApp GIF](https://awakened1712.github.io/hacking/hacking-whatsapp-gif-rce/) | CVE-2019-11932, 2019, no evidence of exploitation | `reallocarray(p, 0)` frees, the old pointer is freed again (CWE-415) | Refused: E0214 moved twice; a file closed twice also E0214 | Removing one pool handle twice traps | E0382 (tried) |
| [Firefox SMIL](https://www.mozilla.org/en-US/security/advisories/mfsa2016-92/) | CVE-2016-9079, 2016, exploited (KEV) | Element pointer kept while the array reallocates (CWE-416) | Refused: E0312, also for `for` and `entry` | An index kept across `remove_at` names another element | E0502 (tried) |
| [Stale handle type confusion](https://github.com/NVIDIA/product-security/tree/main/2026/5861) | CVE-2026-47569, 2026, no evidence; root cause not published | A recycled handle read as the old type (CWE-843) | Trap: stale handle, also after the slot is reused | A handle used with the wrong pool, or an id with the wrong store of the same id type, reads another element | Not compared |
| [Stagefright](https://android.googlesource.com/platform/frameworks/av/+/2434839bbd168469f80dd9a22f1328bc81046398), [OpenSSH](https://www.openssh.org/txt/preauth.adv) | CVE-2015-1538, 2015; CVE-2002-0639, 2002; no confirmed exploitation | Count times size wraps, small allocation, full loop (CWE-190) | Trap: overflow; with `*%`, `trunc` or a negative size, `push` on a full `buf` traps | Nothing found | Release build wraps silently (tried); a `Vec` grows, so no memory error (sure) |
| [Yahoobleed](https://scarybeastsecurity.blogspot.com/2017/05/bleed-continues-18-byte-file-14k-bounty.html) | CVE-2017-9098, 2017, no evidence | Image canvas never initialised, old heap bytes returned (CWE-908) | Refused: E0105 missing field, E0002 `var` without a value; reading past what a `buf` holds traps | A reply kept between requests sends the last user's field | Refused (sure) |
| [OpenSSL renegotiation](https://openssl-library.org/news/secadv/20210325.txt) | CVE-2021-3449, 2021, no evidence | NULL pointer dereferenced (CWE-476) | Refused: E0110, an `option` is not a number | C returning null where the binding says it cannot: the program stops | `Option`, the same (sure) |
| [Dirty COW](https://github.com/dirtycow/dirtycow.github.io/wiki/VulnerabilityDetails) | CVE-2016-5195, 2016, exploited (KEV) | Race between the copy-on-write retry and `madvise` (CWE-362) | Refused: E0312, two tasks may not change one value | With `par for`: E0710, an item may not change what lies outside | Refused by `Send`/`Sync` (sure) |
| Logic race across `await` | CWE-367 pattern | Check, pause, act, on state another request changes | Shared memory refused (E0312); through an owner task and a channel, or through a file, accepted | Both survive, shown running: balance -60, and 160 taken from 200 with 120 left | Survives (tried, balance -60) |
| [Docker cp](https://www.openwall.com/lists/oss-security/2019/05/28/1) | CVE-2018-15664, 2018, no evidence | Path checked, then a symlink swapped in before use (CWE-362) | Survives, shown running: the secret was read through the link | `fs.open` still follows links. `fs.open_under` does not, and is the fix | Not compared |
| Deadlock | Pattern | Two waits on each other | Trap: both the channel cycle and the kept sender pass every check, and stop with a list of who waits for whom | A deadlock beside a timer or other work that goes on is only seen once that ends. Mutexes are 0.5 | Not compared |
| [regreSSHion](https://www.qualys.com/2024/07/01/cve-2024-6387/regresshion.txt) | CVE-2024-6387, 2024, no confirmed exploitation | `syslog()` from a SIGALRM handler (CWE-364) | No signal handlers exist. `interrupt fn` is 0.5 and may need only `par` and `ffi` | Cannot be tested yet | Not compared |
| [Log4Shell](https://logging.apache.org/security.html) | CVE-2021-44228, 2021, exploited (KEV) | User text expanded as lookups that reach out (CWE-917) | An undeclared file read is refused (E0502). Declared, it runs, and `io.fs.read` stands on `log` and every caller | With `net`, `io.net.connect` does the same. Effects say which kind of access, not which file | Not compared |
| Path traversal; [Shellshock](https://www.openwall.com/lists/oss-security/2014/09/24/11) | CWE-22; CVE-2014-6271, 2014, exploited (KEV) | `../` in a name; text reaching a shell | Survives, shown running, with `fs.open` and a built path. A command line as one text is refused (E0110); a shell asked for by name survives | `fs.open_under` is the fix for who uses it, and `proc.command` with an argument for each value. Grants that narrow paths are planned for 0.4 | Not compared |
| [goto fail](https://www.imperialviolet.org/2014/02/22/applebug.html) | CVE-2014-1266, 2014, no evidence | A duplicated jump skips the signature check (CWE-295) | Refused: E0123 nothing reaches this; an unused `bool` and an empty `catch e { }` are E0115 | `_ = check()` and `catch _ { }`, which say that ignoring it is meant | Not compared |
| [xz backdoor](https://www.openwall.com/lists/oss-security/2024/03/29/4) | CVE-2024-3094, 2024, no evidence of use | Planted code changes the host's authentication (CWE-506) | No globals to change. Reaching out is refused (E0502) unless declared, and then `io.fs.write` stands on a decompressor | With `ffi`, the signature says only `ffi`; what C does is not checked | Not compared |
| [protobuf](https://github.com/protocolbuffers/protobuf/security/advisories/GHSA-735f-pc8j-v9w8) | CVE-2024-7254, 2024, no evidence | Recursion per nesting level, no limit (CWE-400) | Trap: `the stack is full: 10000 calls deep` | The denial of service | Aborts on its guard page (tried) |
| [Rack](https://github.com/rack/rack/commit/0cd7e9aa397f8ebb3b8481d67dbac8b4863a7f07) | CVE-2013-0263, 2013, no evidence | HMAC compared with `==`, which stops early | Survives: about 40 times slower for a guess right up to the last byte | Everything, unless the program calls `same_bytes` | Not compared |

"Exploited" means listed in CISA's Known Exploited Vulnerabilities catalog, checked on 2026-12-24, unless a vendor
statement is named on the linked page. "No evidence" means not in the catalog, which does not prove it was never used.

## Survivors

**Logic races across `await`** (`await_race/bug_owner.wave`, `bug_file.wave`, `bug_atomic.wave`). Tasks of one nursery take turns on one
thread, and no two may change one variable, so memory races are refused. A race in the logic is not. In
`bug_owner.wave` the balance has one owner task, as the rules want, and each client asks for the balance and then
withdraws in a second message. Both clients see 100 and both take 80. In `bug_file.wave` the balance is in a file,
and in `bug_atomic.wave` in an atomic that is loaded before a pause and stored after it. The checker passes all three.
The first ends at -60 in 15 of the 20 orders of tasks tried (`wave run --seed 0` to `19`), and
the same seed always gives the same end, so a test can find such a race and play it again. The C and Rust versions, with
a lock around every access, end at -60, and ThreadSanitizer is silent. The SPEC says this itself ("Race conditions are not
ruled out").

**TOCTOU through a symlink** (`toctou_symlink/bug.wave`). `fs.list` says `box/upload` is a regular file; `fs.open`
then opens it by name and follows the link that `run.py` swapped in. It read the secret many times in 4,000
rounds, interpreted and compiled. `bug_folder.wave` loses the same race one step earlier: a link takes the place of the
folder on the way. When this was first written the library had no correct version to offer. Now `fixed.wave` uses
`fs.open_under`, with both races running beside it, and never read the secret. `fs.open` is as it was, and nothing in the
language points from one to the other.

**Path traversal** (`path_traversal/bug.wave`). `"public/{name}"` with `../secret.txt` reads the secret. The effect
`io.fs.read` says the code reads files, not which. `fs.open_under("public", name)` refuses it, but a program that builds
the path and calls `fs.open` is still accepted. Grants are 0.4.

**A command line** (`path_traversal/bug_command.wave`, `bug_shell.wave`). `proc.run` takes a program and its arguments, so
one text with all of it is refused. `proc.command("sh", ["-c", "echo hello {name}"])` is accepted, and runs what is in `name`.
The effect `io.proc` says that programs are started, not which.

**Timing leak** (`timing_leak/bug.wave`). Nothing in the language knows that a value is secret, so nothing asks for
`same_bytes`.

**Variants that survive** where the main bug is caught:
- Data from an earlier user, sent again: a reused buffer (`heartbleed/bug_reused.wave`) or a reply struct kept between
  requests (`uninit_leak/bug_reused.wave`). Everything is initialised, and the bytes are still someone else's. This is
  Heartbleed's effect without its memory error.
- A place kept as a number: an index across `remove_at` (`realloc_iterator/bug_index.wave`), a handle with the wrong
  pool (`stale_handle/bug_wrong_pool.wave`) and an id with the wrong store of the same id type
  (`stale_handle/bug_store.wave`). Each reads another element without a trap. The SPEC lists these as accepted costs.
- Wrong but in bounds: libwebp's table built in a growing `vec` (`libwebp/bug_vec.wave`) decodes wrongly.
- A check that is ignored on purpose: `_ = verify_signature(forged)` (`goto_fail/bug_discarded.wave`) and
  `verify_signature(forged) catch _ { }` (`bug_ignored_failure.wave`). Both are visible in review.
- Through C: `heartbleed/bug_ffi_weak.wave` binds `memcpy` with `requires i64(n) <= len(to) and len(from) >= 1`. `E0802`
  refuses a binding that asks for no length of `from` (`bug_ffi.wave`, `bug_ffi_vacuous.wave`). This one asks for some,
  and `memcpy` reads more. The compiled program reads past the record, and AddressSanitizer reports a
  stack-buffer-overflow. The SPEC trusts linked C and says a wrong length is not detected, so this is not a hole by its
  own terms. It is the one memory error found in a compiled Wave program.
- `xz_backdoor/bug_ffi.wave`: a decompressor with `needs { ffi }` may call `system`. Only checked, never run.

## Proposals

There were six. The first five are carried out, and "What changed" says how: refuse a clause that is always true, offer no
`_ =` for a forgotten check, report an empty `catch`, open files without following links, and `same_bytes`. The fourth also
asked for a way to ask an open `file` its kind and size. `fs.open_under` looks at the kind itself, and the size is still
open. One is left:

- In `--sanitize` builds, put a pool's identity in the unused bits of its handles, or check it on the side, so a
  handle used with the wrong pool traps in tests.

## What the claims rest on

- **Bounds, overflow and stale-handle traps** are checks emitted as C by the backend and checked in the runtime
  (`src/runtime.h`, for example `P_remove` and `index_in`). Both are trusted, and Clang compiles them. The interpreter
  makes the same checks independently, and every run here agreed between the two.
- **Refusals** are the checker's. The hold and linear rules have proofs for core calculi (`proofs/`); the checker's own
  code is tested, not proved. The bypasses tried here were each refused, which is evidence, not proof.
- **Linked C** is outside every guarantee. `null_deref/bug_c.wave` shows the one check at the border (a null result
  where the binding promises none stops the program); `heartbleed/bug_ffi_weak.wave` shows what passes.
- **Effects** are checked inside Wave code only. An extern's effects are its author's claim.

## Limits

- The C programs show the pattern, not the real code. Each is reduced to a few lines. `regresshion/bug.c` replaces
  glibc's allocator with a small one and widens its window, because macOS's malloc survived 20,000 re-entrant calls.
  `deadlock/bug.c` is a lock-order deadlock; the Wave versions are a channel cycle and a kept sender.
- Atomics, mutexes, `par
  for`, interrupts and `net` do not run at all yet.
- Several "survives" rows are logic bugs that no memory-safe language prevents. They are here to show where the line
  is, not to score against Wave.
- Hash flooding and ReDoS were not tried. Wave's maps are seeded, and the SPEC lists a stronger hash as open.
- The timing rows compare the processor time of whole compiled programs, best of nine runs each, start-up included. That
  `same_bytes` has no branch on what it compares was read in the machine code at `-O3`, for arm64 and for x86-64. The
  x86-64 code was not run, and the interpreter makes no such promise.
- `fs.open_under` was tried on macOS only. The interpreter has its own numbers for Linux in `src/interp/under.rs`.
- Exploitation status comes from the CISA catalog and the linked pages, read on 2026-12-24. The Stagefright,
  regreSSHion and NVIDIA rows rest on thinner sources: NVIDIA published one sentence about its bug.
- The SPEC says an effect added to a public function is refused with `E0550` and needs `accept`. The checker reports
  `E0502` with a fix of class `authority`, which `--fix` does not apply. `accept` is a 0.4 feature, so this may be by
  design; it was not looked into further.
