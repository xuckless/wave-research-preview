"""The functions of experiments/dafny/plain.dfy and five more, written once in C.

acsl: Frama-C contract. wave: the same clauses as the language states them, (kind, C condition),
where kind is 'plain' (checked in every build) or 'audit' (checked in tests). ex: `example` lines.
Loop annotations sit in the body as comments, so only WP reads them. All bodies are identical for
every judge. Written before any result was seen."""
SORTED = r"\forall integer i, j; 0 <= i < j < n ==> v[i] <= v[j]"
RD = r"requires 0 <= n <= 1000 && \valid_read(v + (0 .. n-1));"
WR = r"requires 0 <= n <= 1000 && \valid(v + (0 .. n-1));"
COUNT = r"""/*@ logic integer count{L}(long *v, integer n, integer x) =
      n <= 0 ? 0 : count(v, n-1, x) + (v[n-1] == x ? 1 : 0); */
"""
def arr(*xs): return "{" + ",".join(map(str, xs or (0,))) + "}", len(xs)
C = {}
def case(name, sig, body, acsl, wave, call, gen, ex=(), pre="", out="", loop=True):
    C[name] = dict(sig=sig, body=body, acsl=acsl, wave=wave, call=call, gen=gen, ex=ex, pre=pre, out=out)

case("withdraw", "void f(struct account *a, long amount)", "{\n  a->balance -= amount;\n}",
  r"requires \valid(a) && a->balance >= 0; requires 0 < amount <= a->balance; assigns a->balance; ensures a->balance == \old(a->balance) - amount;",
  [("plain", "A->balance == O.balance - x"), ("plain", "A->balance >= 0")],
  "f(A, x);", "A->id = 7; A->version = 3; A->balance = pickpos(); x = A->balance ? 1 + (long)(rnd() % (unsigned long)A->balance) : 1; if (!A->balance) A->balance = 1; O = *A;",
  [("A->balance=10;O=*A;x=4;", "A->balance == 6")], out="A->id, A->balance, A->version")

case("clamp", "long f(long x, long lo, long hi)",
  "{\n  if (x < lo) return lo;\n  if (x > hi) return hi;\n  return x;\n}",
  r"requires lo <= hi; assigns \nothing; ensures lo <= \result <= hi; ensures \result == x || \result == lo || \result == hi;",
  [("plain", "a <= r && r <= b"), ("plain", "r == x || r == a || r == b")],
  "r = f(x, a, b);", "x = pick(); a = pick(); b = pick(); if (a > b) { long t = a; a = b; b = t; }",
  [("x=5;a=0;b=3;", "r == 3"), ("x=-1;a=0;b=3;", "r == 0")], out="r")

case("skip_spaces", "long f(char *s, long n)",
  """{
  long a = 0;
  /*@ loop invariant 0 <= a <= n; loop assigns a; loop variant n - a; */
  while (a < n && s[a] == ' ') a = a + 1;
  return a;
}""", r"requires 0 <= n <= 1000 && \valid_read(s + (0 .. n-1)); assigns \nothing; ensures 0 <= \result <= n;",
  [("plain", "0 <= r && r <= n")], "r = f(s, n);", "GENS",
  [("SETS(\"  ab\");", "r == 2"), ("SETS(\"\");", "r == 0")], out="r")

case("end_of_text", "long f(char *s, long n)",
  """{
  long b = n;
  /*@ loop invariant 0 <= b <= n; loop assigns b; loop variant b; */
  while (b > 0 && s[b - 1] == ' ') b = b - 1;
  return b;
}""", r"requires 0 <= n <= 1000 && \valid_read(s + (0 .. n-1)); assigns \nothing; ensures 0 <= \result <= n;",
  [("plain", "0 <= r && r <= n")], "r = f(s, n);", "GENS",
  [("SETS(\"ab  \");", "r == 2"), ("SETS(\"\");", "r == 0")], out="r")

case("has", "int f(long *v, long n, long x)",
  """{
  /*@ loop invariant 0 <= i <= n; loop invariant \\forall integer k; 0 <= k < i ==> v[k] != x;
      loop assigns i; loop variant n - i; */
  for (long i = 0; i < n; i++)
    if (v[i] == x) return 1;
  return 0;
}""", RD + r" assigns \nothing; ensures \result != 0 ==> (\exists integer k; 0 <= k < n && v[k] == x); ensures \result == 0 ==> (\forall integer k; 0 <= k < n ==> v[k] != x);",
  [("audit", "(r != 0) == ANY(k, 0, n, v[k] == x)")], "r = f(v, n, x);", "GENV(small)",
  [("SETV(1,2,3); x=2;", "r == 1"), ("SETV(1,2,3); x=9;", "r == 0")], out="r")

case("erase", "long f(long *v, long n, long x)",
  """{
  long i = 0;
  /*@ loop invariant 0 <= i <= n <= \\at(n, Pre); loop invariant \\forall integer k; 0 <= k < i ==> v[k] != x;
      loop assigns i, n, v[0 .. \\at(n, Pre)-1]; loop variant n - i; */
  while (i < n) {
    if (v[i] == x) {
      long t = v[i];
      v[i] = v[n - 1];
      v[n - 1] = t;
      n = n - 1;
    } else {
      i = i + 1;
    }
  }
  return n;
}""", WR + r" assigns v[0 .. n-1]; ensures 0 <= \result <= n; ensures \forall integer k; 0 <= k < \result ==> v[k] != x;",
  [("plain", "0 <= r && r <= n"), ("audit", "ALL(k, 0, r, v[k] != x)")], "r = f(v, n, x);", "GENV(small)",
  [("SETV(1,2,1,3); x=1;", "r == 2")], out="r, ARR")

case("lower_bound", "long f(long *v, long n, long x)",
  """{
  long lo = 0;
  long hi = n;
  /*@ loop invariant 0 <= lo <= hi <= n; loop invariant \\forall integer k; 0 <= k < lo ==> v[k] < x;
      loop invariant \\forall integer k; hi <= k < n ==> v[k] >= x; loop assigns lo, hi; loop variant hi - lo; */
  while (lo < hi) {
    long mid = lo + (hi - lo) / 2;
    if (v[mid] < x) lo = mid + 1;
    else hi = mid;
  }
  return lo;
}""", RD + " requires " + SORTED + r"; assigns \nothing; ensures 0 <= \result <= n; ensures \forall integer i; 0 <= i < \result ==> v[i] < x; ensures \forall integer i; \result <= i < n ==> v[i] >= x;",
  [("plain", "0 <= r && r <= n"), ("audit", "ALL(k, 0, r, v[k] < x)"), ("audit", "ALL(k, r, n, v[k] >= x)")],
  "r = f(v, n, x);", "GENV(small) sort(v, n);", [("SETV(1,3,5); x=3;", "r == 1")], out="r")

case("insert_sorted", "void f(long *v, long n, long x)",
  """{
  long i = n;
  /*@ loop invariant 0 <= i <= n; loop invariant \\forall integer k; 0 <= k < i ==> v[k] == \\at(v[k], Pre);
      loop invariant \\forall integer k; i < k <= n ==> v[k] == \\at(v[k-1], Pre) && v[k] > x;
      loop invariant \\forall integer j, k; 0 <= j < k < i ==> v[j] <= v[k];
      loop invariant \\forall integer j, k; i < j < k <= n ==> v[j] <= v[k];
      loop invariant \\forall integer j, k; 0 <= j < i < k <= n ==> v[j] <= v[k];
      loop assigns i, v[0 .. n]; loop variant i; */
  while (i > 0 && v[i - 1] > x) {
    v[i] = v[i - 1];
    i = i - 1;
  }
  v[i] = x;
}""", r"requires 0 <= n <= 1000 && \valid(v + (0 .. n)); requires " + SORTED + r"; assigns v[0 .. n]; ensures \forall integer i, j; 0 <= i < j <= n ==> v[i] <= v[j]; ensures count(v, n+1, x) == \old(count(v, n, x)) + 1;",
  [("audit", "ALL(k, 1, n + 1, v[k - 1] <= v[k])"), ("audit", "cnt(v, n + 1, x) == cnt(o, n, x) + 1")],
  "f(v, n, x);", "GENV1(small) sort(v, n);", [("SETV(1,3,5); x=4;", "v[0] == 1 && v[1] == 3 && v[2] == 4 && v[3] == 5")], pre=COUNT, out="ARR1")

case("sum", "long f(long *v, long n)",
  """{
  long t = 0;
  /*@ loop invariant 0 <= i <= n; loop invariant -i * 1000000 <= t <= i * 1000000; loop assigns i, t; loop variant n - i; */
  for (long i = 0; i < n; i++) t = t + v[i];
  return t;
}""", RD + r" requires \forall integer k; 0 <= k < n ==> -1000000 <= v[k] <= 1000000; assigns \nothing;",
  [], "r = f(v, n);", "GENV(small)", [("SETV(1,2,3);", "r == 6")], out="r")

case("max_of", "long f(long *v, long n)",
  """{
  long m = v[0];
  /*@ loop invariant 1 <= i <= n; loop invariant \\forall integer k; 0 <= k < i ==> v[k] <= m;
      loop invariant \\exists integer k; 0 <= k < i && v[k] == m; loop assigns i, m; loop variant n - i; */
  for (long i = 1; i < n; i++)
    if (v[i] > m) m = v[i];
  return m;
}""", RD + r" requires n > 0; assigns \nothing; ensures \exists integer k; 0 <= k < n && v[k] == \result; ensures \forall integer k; 0 <= k < n ==> v[k] <= \result;",
  [("audit", "ANY(k, 0, n, v[k] == r)"), ("audit", "ALL(k, 0, n, v[k] <= r)")], "r = f(v, n);", "GENVN(small)",
  [("SETV(1,7,3);", "r == 7")], out="r")

case("table_size", "long f(long cap)", "{\n  return cap * 2;\n}",
  r"requires 0 < cap <= 1000000; assigns \nothing; ensures \result == cap * 2;",
  [("plain", "r == x * 2")], "r = f(x);", "x = 1 + rnd() % 1000000;", [("x=8;", "r == 16")], out="r")

case("average", "long f(long a, long b)", "{\n  return a + (b - a) / 2;\n}",
  r"requires 0 <= a <= b; assigns \nothing; ensures a <= \result <= b;",
  [("plain", "a <= r && r <= b")], "r = f(a, b);", "a = pickpos(); b = pickpos(); if (a > b) { long t = a; a = b; b = t; }",
  [("a=2;b=6;", "r == 4")], out="r")

case("number", "long f(char *s, long n)",
  """{
  long t = 0;
  long i = 0;
  /*@ loop invariant 0 <= i <= n; loop invariant t >= 0; loop invariant i <= 0 ==> t == 0;
      loop invariant t < pow10(i); loop assigns i, t; loop variant n - i; */
  while (i < n && s[i] >= '0' && s[i] <= '9') {
    /*@ assert pow10(i) <= 1000000000000; */
    t = t * 10 + (s[i] - '0');
    i = i + 1;
  }
  return t;
}""", r"requires 0 <= n <= 12 && \valid_read(s + (0 .. n-1)); assigns \nothing; ensures \result >= 0;",
  [("plain", "r >= 0")], "r = f(s, n);", "GEND", [("SETS(\"42x\");", "r == 42")],
  pre=r"/*@ logic integer pow10(integer i) = i <= 0 ? 1 : 10 * pow10(i-1); */" + "\n", out="r")

case("reverse", "void f(long *v, long n)",
  """{
  long i = 0;
  long j = n - 1;
  /*@ loop invariant 0 <= i <= n && i + j == n - 1 && j >= i - 1;
      loop invariant \\forall integer k; 0 <= k < i ==> v[k] == \\at(v[n-1-k], Pre) && v[n-1-k] == \\at(v[k], Pre);
      loop invariant \\forall integer k; i <= k <= j ==> v[k] == \\at(v[k], Pre);
      loop assigns i, j, v[0 .. n-1]; loop variant j - i + 1; */
  while (i < j) {
    long t = v[i];
    v[i] = v[j];
    v[j] = t;
    i = i + 1;
    j = j - 1;
  }
}""", WR + r" assigns v[0 .. n-1]; ensures \forall integer k; 0 <= k < n ==> v[k] == \old(v[n-1-k]);",
  [("audit", "ALL(k, 0, n, v[k] == o[n - 1 - k])")], "f(v, n);", "GENV(small)", [("SETV(1,2,3);", "v[0] == 3 && v[2] == 1")], out="ARR")

case("saturating_add", "long f(long a, long b)",
  """{
  if (b > 0 && a > 9223372036854775807 - b) return 9223372036854775807;
  if (b < 0 && a < -9223372036854775807 - 1 - b) return -9223372036854775807 - 1;
  return a + b;
}""", r"assigns \nothing; ensures \result == (a + b > 9223372036854775807 ? 9223372036854775807 : (a + b < -9223372036854775807 - 1 ? -9223372036854775807 - 1 : a + b));",
  [("plain", "b >= 0 ? r >= a : r <= a"), ("plain", "r == MAX || r == MIN || r - b == a")], "r = f(a, b);", "a = pick(); b = pick();",
  [("a=1;b=2;", "r == 3"), ("a=MAX;b=1;", "r == MAX")], out="r")

case("is_sorted", "int f(long *v, long n)",
  """{
  /*@ loop invariant 1 <= i; loop invariant i <= n || n <= 1; loop invariant \\forall integer j, k; 0 <= j < k < i && k < n ==> v[j] <= v[k];
      loop assigns i; loop variant n - i; */
  for (long i = 1; i < n; i++)
    if (v[i - 1] > v[i]) return 0;
  return 1;
}""", RD + r" assigns \nothing; ensures \result != 0 ==> (" + SORTED + r"); ensures \result == 0 ==> (\exists integer k; 1 <= k < n && v[k-1] > v[k]);",
  [("audit", "(r != 0) == ALL(k, 1, n, v[k - 1] <= v[k])")], "r = f(v, n);", "GENV(small) if (rnd() % 2) sort(v, n);",
  [("SETV(1,2,2);", "r == 1"), ("SETV(2,1);", "r == 0")], out="r")
