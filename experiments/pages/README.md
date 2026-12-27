# Pages of 2 MiB: tried, and left out

Linux gives a program pages of 2 MiB where it asks for them with `madvise(MADV_HUGEPAGE)`. Then there are fewer to fetch and
fewer to look up. `runtime.patch` asks for them for large blocks, and `pages.py` measures from which size on that pays. We do
not do it, because of what `waits.c` shows.

- **What it gives** (`pages.out`, milliseconds and MB): a copy of 8 million numbers takes 6.3 ms in place of 18, and sorting
  them 100 to 103 in place of 117. Everything else and everything smaller is the same, wherever the limit is between 2 and 32 MiB.
- **What it costs** (`waits.out`): whoever asks waits until the system has made room for such a page. To touch 64 MB takes 44 to
  57 ms in place of 12, and one touch of one page up to 84 ms in place of 0.4. That is on a machine as it is after a day of
  work, with 2.7 GB free and 22 GB in the cache of files, and with memory that was scattered on purpose it is no different.
  The system stopped 300 to 600 times in each run to move pages together, and still gave small ones for most requests.

A server that answers in microseconds would stand still for that long, with all tasks of the thread. A program cannot know
beforehand whether large pages are free, and what waits is a plain write to memory. So it is no matter of the limit, and there
is no switch for it either.

Measured on 2026-12-26 on Linux 7.3 with an i7-14700F and 32 GB, where `enabled` and `defrag` say `madvise`, as they mostly do.
The patch is for c5060be. `waits.c` needs nothing of Wave:

```sh
clang -O2 experiments/pages/waits.c -o waits
for huge in 0 1 0 1; do ./waits touch 60 $huge; done
```
