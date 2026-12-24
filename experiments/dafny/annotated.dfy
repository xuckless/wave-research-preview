// Functions from SPEC.md and examples/, with 64-bit integers and only the contracts the language
// version states, plus loop invariants, two missing preconditions and one lemma. Compare plain.dfy.
newtype i64 = x: int | -0x8000_0000_0000_0000 <= x < 0x8000_0000_0000_0000
const MAX: int := 0x7fff_ffff_ffff_ffff
class Vec { var d: seq<i64>  }

method Withdraw(balance: i64, amount: i64) returns (r: i64)
  requires balance >= 0 && amount > 0 && amount <= balance
  ensures r == balance - amount
  ensures r >= 0
{ r := balance - amount; }

method Clamp(x: i64, lo: i64, hi: i64) returns (r: i64)
  requires lo <= hi
  ensures lo <= r <= hi
  ensures r == x || r == lo || r == hi
{ if x < lo { r := lo; } else if x > hi { r := hi; } else { r := x; } }

method SkipSpaces(s: seq<char>) returns (a: i64)
  requires |s| <= MAX
  ensures 0 <= a as int <= |s|
{ a := 0; while a < |s| as i64 && s[a] == ' ' invariant 0 <= a as int <= |s| { a := a + 1; } }

method EndOfText(s: seq<char>) returns (b: i64)
  requires |s| <= MAX
  ensures 0 <= b as int <= |s|
{ b := |s| as i64; while b > 0 && s[b - 1] == ' ' invariant 0 <= b as int <= |s| { b := b - 1; } }

method Trim(s: seq<char>) returns (r: seq<char>)
  requires |s| <= MAX
  ensures |r| <= |s|
{ var a := SkipSpaces(s); var b := EndOfText(s); if a > b { return []; } r := s[a..b]; }

method Has(v: seq<i64>, x: i64) returns (r: bool)
  requires |v| <= MAX
  ensures r == (x in v)
{ var i: i64 := 0; while i < |v| as i64 invariant 0 <= i as int <= |v| invariant x !in v[..i] { if v[i] == x { return true; } i := i + 1; } r := false; }

method Erase(v: array<i64>, x: i64) returns (n: i64)
  requires v.Length <= MAX
  modifies v
  ensures 0 <= n as int <= v.Length
  ensures forall k :: 0 <= k < n as int ==> v[k] != x
{
  n := v.Length as i64; var i: i64 := 0;
  while i < n invariant 0 <= i <= n && n as int <= v.Length invariant forall k :: 0 <= k < i as int ==> v[k] != x { if v[i] == x { v[i], v[n - 1] := v[n - 1], v[i]; n := n - 1; } else { i := i + 1; } }
}

method LowerBound(v: seq<i64>, x: i64) returns (lo: i64)
  requires |v| <= MAX
  requires forall i, j :: 0 <= i < j < |v| ==> v[i] <= v[j]
  ensures 0 <= lo as int <= |v|
  ensures forall i :: 0 <= i < lo as int ==> v[i] < x
  ensures forall i :: lo as int <= i < |v| ==> v[i] >= x
{
  lo := 0; var hi: i64 := |v| as i64;
  while lo < hi invariant 0 <= lo <= hi && hi as int <= |v| invariant forall i :: 0 <= i < lo as int ==> v[i] < x invariant forall i :: hi as int <= i < |v| ==> v[i] >= x { var mid := lo + (hi - lo) / 2; if v[mid] < x { lo := mid + 1; } else { hi := mid; } }
}

function Count(v: seq<i64>, x: i64): nat { if |v| == 0 then 0 else (if v[|v|-1] == x then 1 else 0) + Count(v[..|v|-1], x) }

lemma CountCat(a: seq<i64>, b: seq<i64>, x: i64) ensures Count(a + b, x) == Count(a, x) + Count(b, x)
{ if |b| == 0 { assert a + b == a; } else { assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1]; CountCat(a, b[..|b| - 1], x); } }

method InsertSorted(v: seq<i64>, x: i64) returns (r: seq<i64>)
  requires |v| < MAX
  requires forall i, j :: 0 <= i < j < |v| ==> v[i] <= v[j]
  ensures |r| == |v| + 1
  ensures forall i, j :: 0 <= i < j < |r| ==> r[i] <= r[j]
  ensures Count(r, x) == Count(v, x) + 1
{ var k := LowerBound(v, x); r := v[..k] + [x] + v[k..]; CountCat(v[..k] + [x], v[k..], x); CountCat(v[..k], [x], x); CountCat(v[..k], v[k..], x); assert v == v[..k] + v[k..]; }

method Sum(v: seq<i64>) returns (t: i64)
  requires |v| <= 1000000 && forall x :: x in v ==> -1000000 <= x <= 1000000
{ t := 0; var i: i64 := 0; while i < |v| as i64 invariant 0 <= i as int <= |v| invariant -1000000 * i as int <= t as int <= 1000000 * i as int { assert v[i] in v; t := t + v[i]; i := i + 1; } }

method MaxOf(v: seq<i64>) returns (m: i64)
  requires 0 < |v| <= MAX
  ensures m in v
  ensures forall x :: x in v ==> x <= m
{ m := v[0]; var i: i64 := 1; while i < |v| as i64 invariant 1 <= i as int <= |v| invariant m in v[..i] invariant forall x :: x in v[..i] ==> x <= m { assert v[..i + 1] == v[..i] + [v[i]]; if v[i] > m { m := v[i]; } i := i + 1; } assert v[..i] == v; }

method TableSize(cap: i64) returns (n: i64)
  requires 0 < cap <= 1000000
  ensures n == cap * 2
{ n := cap * 2; }

method Probe(index: seq<i64>, keys: seq<i64>, h: i64, key: i64) returns (i: i64)
  requires 0 < |index| < MAX
  requires h >= 0
  requires forall k :: 0 <= k < |index| ==> 0 <= index[k] as int <= |keys|
  ensures 0 <= i as int < |index|
  decreases *
{
  var cap := |index| as i64; i := h % cap;
  while index[i] != 0 invariant 0 <= i < cap decreases * { if keys[index[i] - 1] == key { return; } i := (i + 1) % cap; }
}

method Number(s: seq<char>, start: i64) returns (n: i64, at: i64)
  requires 0 <= start as int <= |s| <= MAX && |s| - start as int <= 18
  ensures start as int <= at as int <= |s|
{
  n := 0; at := start;
  ghost var p := 1; PowTable();
  while at < |s| as i64 && '0' <= s[at] <= '9'
    invariant start <= at && at as int <= |s| invariant 0 <= n as int < p invariant p == Pow(at as int - start as int) invariant p <= 1_000_000_000_000_000_000
  { PowMono(at as int - start as int + 1, 18); p := p * 10; n := n * 10 + (s[at] as int - '0' as int) as i64; at := at + 1; }
}

method Average(a: i64, b: i64) returns (m: i64)
  requires 0 <= a <= b
  ensures a <= m <= b
{ m := a + (b - a) / 2; }

function Pow(k: nat): nat { if k == 0 then 1 else 10 * Pow(k - 1) }
lemma PowMono(a: nat, b: nat) requires a <= b ensures Pow(a) <= Pow(b) { if a < b { PowMono(a, b - 1); } }
lemma PowTable() ensures Pow(18) == 1_000_000_000_000_000_000 { assert Pow(6) == 1_000_000; assert Pow(12) == 1_000_000_000_000 by { assert Pow(9) == 1_000_000_000; } assert Pow(15) == 1_000_000_000_000_000; }
