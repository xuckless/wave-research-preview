"""Where the time of a map, a filter and a sort on several threads goes: causes.wave, part by part, and with other C in three places.

    python3 experiments/par/causes.py [THREADS… TASKS…]        # after `cargo build --release`

Microseconds, medians of all rounds of three starts, which take turns. `now` is what the compiler makes. In `other` the room of
a result has pages that nobody has touched, whole lists are put behind each other by all threads, and so are two halves of a sort.
"""
import os, re, statistics, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.append(os.path.join(HERE, "..", "..", "tools"))
import cache
WAVE = os.path.join(HERE, "..", "..", "target", "release", "wave")
THREADS = [int(n) for n in sys.argv[1:] if n.isdigit()] or [1, 2, 4, 8, 16]
TASKS = [a for a in sys.argv[1:] if not a.isdigit()]
# The length, the rounds of one start, and the parts.
ROWS = {
    "map": (8_000_000, 5, ["room", "fill", "fill again", "pieces", "by block", "one loop"]),
    "keep": (8_000_000, 5, ["pieces", "by push", "by block"]),
    "map_text": (1_000_000, 9, ["pieces", "by push", "by block"]),
    "sort_text": (1_000_000, 5, ["eighths", "to 4", "to 2", "to 1", "look", "sort", "cut joins"]),
}
# Every thread takes the next of COUNT items.
CREW = """
typedef struct { void (*run)(void *, int64_t); void *with; int64_t count; _Atomic int64_t next; } crew;
static void *crew_works(void *p) { crew *c = p; for (int64_t i; (i = c->next++) < c->count;) c->run(c->with, i); return NULL; }
static void crew_does(int64_t count, void (*run)(void *, int64_t), void *with) {
  crew c = {run, with, count};
  pthread_t all[WAVE_CORES];
  for (int i = 1; i < WAVE_CORES; i++) pthread_create(&all[i], NULL, crew_works, &c);
  crew_works(&c);
  for (int i = 1; i < WAVE_CORES; i++) pthread_join(all[i], NULL);
}
"""
FRESH = "return ({out}){{calloc(n_0, 8), n_0, n_0}};"
BLOCKS = """
typedef struct {{ {list} each; __typeof__((({list} *)0)->data->data) out; int64_t *from; }} {name}_job;
static void {name}_one(void *p, int64_t i) {{
  {name}_job *j = p;
  memcpy(j->out + j->from[i], j->each.data[i].data, j->each.data[i].len * sizeof *j->out);
  if (j->each.data[i].cap) wave_free(ROOM(j->each.data[i]));
}}
"""
BLOCKS_BODY = """
int64_t n = each_0.len, all = 0, *from = malloc((n + 1) * 8);
for (int64_t i = 0; i < n; i++) from[i] = all, all += each_0.data[i].len;
{name}_job j = {{each_0, malloc(all * sizeof *j.out), from}};
crew_does(n, {name}_one, &j);
free(from);
if (each_0.cap) wave_free(ROOM(each_0));
return ({out}){{j.out, all, all}};
"""
# Each piece of the result is found by itself. Of equal ones that of the first half comes first.
JOIN = """
enum { BIT = 16384 };
typedef struct { string *v, *out; int64_t n, half; bool back; } joins;
static void joins_one(void *p, int64_t at) {
  joins *j = p;
  int64_t d = at * BIT, end = d + BIT < j->n ? d + BIT : j->n, pair = d / (2 * j->half) * 2 * j->half;
  if (j->back) { memcpy(j->v + d, j->out + d, (end - d) * sizeof(string)); return; }
  while (d < end) {
    int64_t mid = pair + j->half < j->n ? pair + j->half : j->n, stop = mid + j->half < j->n ? mid + j->half : j->n, most = end < stop ? end : stop;
    string *a = j->v + pair, *b = j->v + mid;
    int64_t na = mid - pair, nb = stop - mid, k = d - pair, low = k > nb ? k - nb : 0, high = k < na ? k : na;
    while (low < high) { int64_t x = (low + high) / 2; if (order$string(&b[k - 1 - x], &a[x]) < 0) high = x; else low = x + 1; }
    int64_t i = low, l = k - low;
    for (; d < most; d++) { bool later = l < nb && (i >= na || order$string(&b[l], &a[i]) < 0); j->out[d] = *(later ? b + l : a + i), l += later, i += !later; }
    pair = stop;
  }
}
"""
JOIN_BODY = """
if (WIDTH > (LEN + 7) / 8) {
  joins j = {DATA, malloc(LEN * sizeof(string)), LEN, WIDTH / 2};
  crew_does((LEN + BIT - 1) / BIT, joins_one, &j);
  j.back = true;
  crew_does((LEN + BIT - 1) / BIT, joins_one, &j);
  free(j.out);
  return (UNIT){0};
}
"""


def do(*command):
    return subprocess.run(command, check=True, capture_output=True, text=True, timeout=300).stdout


def load():
    return " ".join(f"{x:.1f}" for x in os.getloadavg())


def other(c):
    """The same program with C of ours in three places."""
    def body(name, make):
        nonlocal c
        heads = list(re.finditer(rf"^static (\S+) ({name}\$\w+)\((.*)\) \{{\n", c, re.M))
        assert heads, name
        for h in reversed(heads):
            before, within = make(*h.groups())
            c = c[:h.start()] + before + h[0] + within + c[h.end():]

    def blocks(out, name, params):
        list_ = re.search(r"(\S+) each_0", params)[1]
        return BLOCKS.format(list=list_, name=name), BLOCKS_BODY.format(name=name, out=out)

    def halves(out, name, params):
        data, length, width = re.search(r"(\w+), int64_t (\w+), int64_t (\w+)$", params).groups()
        words = {"LEN": length, "DATA": data, "WIDTH": width, "UNIT": out}
        return JOIN, re.sub("|".join(words), lambda w: words[w[0]], JOIN_BODY)

    body("fresh", lambda out, name, params: ("", FRESH.format(out=out)))
    body("by_block", blocks)
    body("halved", halves)
    first = c.index("\nstatic ", c.index("wave_items_take"))
    return c[:first] + CREW + c[first:]


with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as at:
    made = os.path.join(at, "causes.c")
    do(WAVE, "build", os.path.join(HERE, "causes.wave"), "-o", made)
    text = open(made).read()
    for way, c in [("now", text), ("other", other(text))]:
        open(f"{at}/{way}.c", "w").write(c)
        for n in THREADS:
            # As in work.py.
            do("clang", "-O3", "-std=gnu11", "-w", "-fno-strict-aliasing", "-ffp-contract=off", "-fno-finite-loops", "-fstack-clash-protection", "-fbracket-depth=65536",
               "-mllvm", "-enable-constraint-elimination=false", f"-DWAVE_CORES={n}", f"{at}/{way}.c", "-lm", "-lpthread", "-o", f"{at}/{way}{n}")
    for task, (length, rounds, parts) in ROWS.items():
        if TASKS and task not in TASKS:
            continue
        print(f"{task + ' ' + str(length):24}" + "".join(f"{p:>12}" for p in parts) + f"     load {load()}")
        ways, got, came = [(way, n) for n in THREADS for way in ("now", "other")], {}, set()
        for _ in range(3):
            for way in ways:
                said = do(f"{at}/{way[0]}{way[1]}", task, str(length), str(rounds))
                said, end = said.split("came ")
                came.add(end)
                got.setdefault(way, []).extend([int(x) for x in r.split()] for r in said.split("round")[1:])
        assert len(came) == 1, came
        for way in ways:
            print(f"  {way[1]:>3} threads, {way[0]:9}" + "".join(f"{statistics.median(r[k] for r in got[way]):>12.0f}" for k in range(len(parts))), flush=True)
    print("load at the end", load())
