#!/usr/bin/env python3
"""Compares the block sum of `src/runtime.h` with adding one by one, on numbers around every limit of its check.

    python3 experiments/backend/sum_edges.py
"""
import subprocess, sys, tempfile
from pathlib import Path

runtime = (Path(__file__).resolve().parents[2] / "src/runtime.h").read_text()
start = runtime.index("static int64_t total_i64(")
C = r"""
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
typedef int wave_at;
static jmp_buf trapped;
static int one_by_one;
static int64_t add_i64(int64_t a, int64_t b, wave_at at) {
  int64_t r;
  one_by_one++;
  if (__builtin_add_overflow(a, b, &r)) longjmp(trapped, 1);
  return r;
}
""" + runtime[start:runtime.index("\n}\n", start) + 3] + r"""
static uint64_t x = 88172645463325252ull;
static uint64_t next(void) { x ^= x << 13; x ^= x >> 7; return x ^= x << 17; }
#define AROUND(p) (1ll << p) - 1, 1ll << p, -(1ll << p), -(1ll << p) - 1
int main(void) {
  static int64_t v[3000];
  int64_t near[] = {AROUND(52), AROUND(53), AROUND(54), AROUND(62), AROUND(32), INT64_MAX, INT64_MIN, -1, 0, 1};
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
    fast += !one_by_one;
    wrong += must_trap != did_trap || (!must_trap && got != right);
  }
  printf("200000 lists: %d trap, %d never went one by one, %d differ\n", traps, fast, wrong);
  return wrong != 0;
}
"""
with tempfile.TemporaryDirectory() as folder:
    Path(folder, "t.c").write_text(C)
    subprocess.run(["clang", "-O3", f"{folder}/t.c", "-o", f"{folder}/t"], check=True)
    sys.exit(subprocess.run([f"{folder}/t"]).returncode)
