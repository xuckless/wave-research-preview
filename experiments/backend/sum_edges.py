#!/usr/bin/env python3
"""Compares the block sum of `src/runtime.h` with adding one by one, on numbers around every limit of its check: the one
for this processor and the one that Clang widens. Each limit is then set wrong on purpose, which must show.

    python3 experiments/backend/sum_edges.py
"""
import platform, subprocess, sys, tempfile
from pathlib import Path

runtime = (Path(__file__).resolve().parents[2] / "src/runtime.h").read_text()
start, last = runtime.index("#if defined(__AARCH64EL__)"), runtime.index("static int64_t total_i64(")
code = runtime[start:runtime.index("\n}\n", last) + 3]
# What to change, and what to compile with. `-DWAVE_MEASURED` is what `wave facts` looks at: the one for any processor.
PORTABLE = ["-DWAVE_MEASURED"]
RIGHT = [("this processor", "", "", []), ("any processor", "", "", PORTABLE)]
WRONG = [("total within 2^63", "(1ull << 62) < 1ull << 63", "(1ull << 63) < ~0ull", []), ("lowest number", "-(1 << 20)", "-(1 << 21)", PORTABLE),
         ("highest number", "most < 1 << 20", "most < 1 << 21", PORTABLE)]
if platform.machine() == "arm64":
    WRONG.append(("sizes together", "(1 << 19) - 512", "1 << 20", []))
C = r"""
#include <setjmp.h>
#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <string.h>
typedef int wave_at;
static jmp_buf trapped;
static int one_by_one;
static int64_t add_i64(int64_t a, int64_t b, wave_at at) {
  int64_t r;
  one_by_one++;
  if (__builtin_add_overflow(a, b, &r)) longjmp(trapped, 1);
  return r;
}
""", r"""
static uint64_t x = 88172645463325252ull;
static uint64_t next(void) { x ^= x << 13; x ^= x >> 7; return x ^= x << 17; }
#define AROUND(p) (1ll << p) - 1, 1ll << p, -(1ll << p), -(1ll << p) - 1
int main(void) {
  static int64_t v[3000];
  int64_t near[] = {AROUND(52), AROUND(53), AROUND(54), AROUND(62), AROUND(32), 11ll << 49, -(11ll << 49), INT64_MAX, INT64_MIN, -1, 0, 1};
  int kinds = sizeof near / sizeof *near, traps = 0, fast = 0, wrong = 0;
  for (int list = 0; list < 200000; list++) {
    int64_t len = next() % 3000, from = next() % 2 ? near[next() % kinds] : (int64_t)next() >> 20;
    int64_t same = near[next() % kinds];
    int shift = 8 + next() % 24, kind = next() % 2;
    for (int64_t i = 0; i < len; i++) v[i] = kind ? same : (int64_t)next() >> shift;
    if (len && next() % 3 == 0) v[next() % len] = near[next() % kinds];
    int64_t right = from;
    int must_trap = 0;
    for (int64_t i = 0; i < len && !must_trap; i++) must_trap = __builtin_add_overflow(right, v[i], &right);
    volatile int64_t got = 0;
    volatile int did_trap = 0;
    one_by_one = 0;
    if (setjmp(trapped)) did_trap = 1;
    else got = total_i64(from, v, len, 0);
    traps += must_trap;
    fast += one_by_one < 4; // what is left after the last four
    wrong += must_trap != did_trap || (!must_trap && got != right);
  }
  printf("200000 lists: %d trap, %d with no block one by one, %d differ\n", traps, fast, wrong);
  return wrong != 0;
}
"""
with tempfile.TemporaryDirectory() as folder:
    def differs(what, right, wrong, flags):
        assert right in code, f"runtime.h changed: say where the limit is for {what}"
        Path(folder, "t.c").write_text(C[0] + code.replace(right, wrong) + C[1])
        subprocess.run(["clang", "-O3", *flags, f"{folder}/t.c", "-o", f"{folder}/t"], check=True)
        print(f"{what + ':':22}", end="", flush=True)
        return subprocess.run([f"{folder}/t"]).returncode != 0

    failed = [differs(*row) for row in RIGHT]
    print("With a wrong limit:")
    sys.exit(any(failed) or not all([differs(*row) for row in WRONG]))
