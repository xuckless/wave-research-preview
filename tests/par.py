"""Loops that run on every core, under the sanitizers: random programs of `tools/cores.py`, whose model knows what they
print, and those of ROWS.

  python3 tests/par.py [SEED]     ROWS and a minute of random programs, under each of SANITIZERS
  python3 tests/par.py mistakes   each of MISTAKES put into a copy of the C, which some row has to notice

A thread may stop for a moment before it takes items, before and after it runs them, and wherever threads that have tasks meet, or most mistakes would show once in a thousand runs.
There are eight threads whatever the machine has. JOBS says how many programs are built and run at once, 2 if it does not.
`cargo build` comes first.
"""
import functools, os, random, shutil, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import cache, cores

WAVE = os.environ.get("WAVE", os.path.join(ROOT, "target", "debug", "wave"))
DRIVER = os.path.join(ROOT, "vendor", "libratev")
JOBS = int(os.environ.get("JOBS", 2))
SECONDS = 60
FLAGS = ["-std=gnu11", "-O1", "-g", "-w", "-fno-strict-aliasing", "-ffp-contract=off", "-fno-finite-loops", "-fbracket-depth=65536", "-DWAVE_CORES=8", "-fno-sanitize-recover=all"]
# What people get allocates for itself, so the threads are watched with that as well.
SANITIZERS = {"address,undefined": ["-fsanitize=address,undefined", "-DWAVE_CHECKED"], "thread": ["-fsanitize=thread", "-DWAVE_CHECKED"], "as shipped": ["-fsanitize=thread"]}
# The sanitizers have an answer of their own to a full stack, and need more of it for each call than there is.
# "none" has small stacks, since the program that it is for touches all of one.
# With the last two the system soon has no room for another stack. The program takes the first one itself.
STACKS = {"no helper": 1, "two helpers": 3}
# So it does for a driver. The program opens the first one itself.
DRIVERS = {"second driver fails": 1, "fourth driver fails": 3}
# One that sent a note to a thread before it rings, and looks once more whether it has to when the program is ending.
SLOW = "slow to ring"
# A thread takes a while until it can be given anything.
LATE = "slow to start"
# Each folder takes a while to list, and whoever does it stands still.
FOLDERS = "slow folders"
# Room for the 10,000 calls that a program may have open, and no more: one that does not count them fills it.
DEEP = "a small stack"
# As many threads as that, where the others have eight.
CORES = {f"{n} at once": n for n in (1, 2, 3)}
CHECKS = {**SANITIZERS, **{how: [*SANITIZERS["thread"], "-UWAVE_CORES", f"-DWAVE_CORES={n}"] for how, n in CORES.items()}, DEEP: [*SANITIZERS["address,undefined"], "-DWAVE_STACK=((size_t)128<<20)"], **dict.fromkeys([SLOW, LATE, FOLDERS], SANITIZERS["address,undefined"]), "none": ["-fstack-clash-protection", "-DWAVE_CHECKED", "-DWAVE_STACK=((size_t)32<<20)"], **dict.fromkeys([*STACKS, *DRIVERS], SANITIZERS["address,undefined"])}
ONLY = {"run/par_for": [*SANITIZERS, *STACKS], **dict.fromkeys(["run/pieces", "run/joined", "run/sorted"], [*SANITIZERS, *CORES]), **dict.fromkeys(["tasks/par_await", "tasks/par_across"], [*SANITIZERS, *STACKS, *DRIVERS]), "tasks/par_inner": [*SANITIZERS, SLOW, LATE], "tasks/par_folders": [*SANITIZERS, FOLDERS], "run/par_large_frames": ["none"], "run/par_traps deep": [DEEP]}
FULL = "trap: the stack is full, in `deep`\n" if sys.platform == "darwin" else "the stack is full\n"
# What each program is given, prints and says when it stops.
ROWS = {
    "run/par_for": ([], "0 256000\n10 17\n14984\nodd 201\n", ""),
    "run/pieces": ([], "20000: -2124686.6758065904\n2858: -2124686.6758065904\n20: -2124686.6758065876\n1: -2124686.675806582\n1: -2124686.675806582\ntrue A NAME THAT LIES ON THE HEAP, 999\n50 pieces\n2999 first\n699 first\n[]\n", ""),
    "run/joined": ([], "560 true true\n12671 true true\n6 true\n[] [1, 2, 3]\n", ""),
    "run/sorted": ([], "40003 texts, true\ntrue true\ntrue true\ntrue\n6999 first\n", ""),
    "tasks/par": ([], "1124750\n", ""),
    "tasks/mutex_threads": ([], "5000 313 0 12000\n", ""),
    "tasks/par_await": ([], "8064\n", ""),
    "tasks/par_across": ([], "wakes true true\nleaves 20200 200\nfails item 3 0\nlate 4950\ncalled off 40 0\nboxes 7920\none of 6\none of 6\none of 6\none of 6\none of 6\none of 6\n", ""),
    "tasks/par_away": ([], "60 of 60\n", ""),
    "tasks/par_inner": ([], "120\n", ""),
    "tasks/par_files": ([], "7 of 7 have one\n", ""),
    "tasks/par_folders": ([], "asked: true\n0 late, found some: true\n", ""),
    "tasks/cut_reads": ([], "12 cut, 0 late, some read whole: true\n", ""),
    "net/crowd": ([], "." * 200 + "\n200 right\n60 ended elsewhere\nover\n", ""),
    "net/crowd few": ([], "." * 200 + "\n200 right\nfiles ran out\n60 ended elsewhere\nover\n", ""),
    # Which tasks are where depends on the machine, so only the start is compared.
    "tasks/par_across stuck": (["stuck"], "", "trap: deadlock: no task can go on, and nothing is left that could wake one"),
    "tasks/par_across trap": (["trap"], "", "trap: 7 / 0 divides by zero\n"),
    "run/par_traps one": (["one"], "begun\n", "trap: 7 / 0 divides by zero\n"),
    "run/par_traps all": (["all"], "begun\n", "trap: 1 / 0 divides by zero\n"),
    "run/par_large_frames": ([], "", FULL),
    "run/par_traps deep": (["deep"], "begun\n", "trap: the stack is full: 10000 calls deep, in `deeper`; `calls` in wave.toml sets how many\n"),
}
# How many files a program may have open.
FILES = {"tasks/par_files": 16, "net/crowd few": 64}
RUN = "l->run(l, from, l->count - from < run ? l->count : from + run);"
TAKE = "int64_t from = atomic_fetch_add(&l->next, run);"
# Where threads that have tasks meet.
MEET = ["static void wave_take_lock(wave_lock *l) {", "static void wave_let_go(wave_lock *l) {", "  int asleep = atomic_load(&to->asleep);", "  atomic_store(&x->asleep, rests ? RESTS : SLEEPS);", "  wave_offered offer = OFFER;"]
PAUSE = "if ((wave_clock() >> 5) % 16 == 0) usleep(wave_clock() % 200);"


@functools.cache
def driver(folder, how):
    """The objects of the driver, for programs whose threads wake each other through it."""
    into = tempfile.mkdtemp(dir=folder)
    parts = [os.path.join(DRIVER, f"{p}.c") for p in ["common", "socket", "posix", "version", *(["epoll", "uring"] if sys.platform == "linux" else ["kqueue"])]]
    subprocess.run(["clang", *FLAGS, *CHECKS[how], "-c", *parts], cwd=into, check=True, timeout=300)
    return [os.path.join(into, f) for f in os.listdir(into)]


def watched(folder, program, out, how):
    """Compiles a program with one of CHECKS and nothing changed. `wave build` offers no sanitizer for threads."""
    subprocess.run([WAVE, "build", program, "-o", out + ".c"], check=True, timeout=120)
    subprocess.run(["clang", *FLAGS, *CHECKS[how], out + ".c", *driver(folder, how), "-lm", "-o", out], check=True, timeout=300)


def built(folder, name, how, mistake=None):
    """Compiles `name.wave` of `folder` with the pauses in it, and perhaps with one place changed."""
    out = os.path.join(folder, name)
    text = subprocess.run([WAVE, "build", out + ".wave", "-o", out + ".c"], capture_output=True, text=True, timeout=120)
    assert text.returncode == 0, text.stdout[:500] + text.stderr[:500]
    text = open(out + ".c").read()
    few = [("the stacks", "  return stack == MAP_FAILED", f"  static int given;\n  return given++ >= {STACKS[how]} || stack == MAP_FAILED")] if how in STACKS else []
    few += [("the drivers", "  x->io.driver = ratev_driver_open(256);", f"  static _Atomic int given;\n  x->io.driver = given++ >= {DRIVERS[how]} ? -EMFILE : ratev_driver_open(256);")] if how in DRIVERS else []
    few += [("the start", "  task *t = wave_tasks_open(&g->x, REAL, 0);", "  usleep(2000);\n  task *t = wave_tasks_open(&g->x, REAL, 0);")] if how == LATE else []
    few += [("the folders", "  int fd = file_at(AT_FDCWD, name.data, O_RDONLY | O_DIRECTORY | O_CLOEXEC, pace);", "  usleep(3000000);\n  int fd = file_at(AT_FDCWD, name.data, O_RDONLY | O_DIRECTORY | O_CLOEXEC, pace);")] if how == FOLDERS else []
    if how == SLOW:
        ring = text[text.index(MEET[2]):text.index("}\n/// Does what the notes say")]
        again = f"  if (to->number && wave_here && wave_here->number > to->number) {{\n    for (int k = 0; k < 200 && !ends; k++) usleep(1000);\n    usleep(5000);\n  }}\n{MEET[2]}\n  (void)asleep;\n"
        few = [("the ring", ring, "  do {\n" + ring.replace("return;", "break;") + "  } while (0);\n" + again), ("the ring", "static void wave_send(", "static _Atomic bool ends;\nstatic void wave_send("),
               ("the end", "static void wave_threads_close(void) {\n", "static void wave_threads_close(void) {\n  ends = true;\n")]
    for what, old, new in [*few, ("the pauses", RUN, f"{PAUSE} {RUN} {PAUSE}"), ("the pauses", TAKE, f"{PAUSE} {TAKE}"), *([mistake[:3]] if mistake else [])]:
        assert text.count(old) >= 1, f"{what}: there is no {old}"
        text = text.replace(old, new)
    if "wave_across" in text:
        for at in MEET:
            assert at in text, f"the pauses: there is no {at}"
            text = text.replace(at, f"{at} {PAUSE}" if at.endswith("{") else f"{PAUSE} {at}")
    clang = subprocess.run(["clang", *FLAGS, *CHECKS[how], "-x", "c", "-", "-x", "none", *(driver(os.path.dirname(folder), how) if "wave_across" in text else []), "-lm", "-o", out], input=text, capture_output=True, text=True, timeout=300)
    assert clang.returncode == 0, clang.stderr[:2000]
    return out


def ran(program, args, files=None):
    p = subprocess.run([*(["sh", "-c", f'ulimit -n {files} && exec "$0" "$@"'] if files else []), program, *args], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=20, env={**os.environ, "ASAN_OPTIONS": "detect_stack_use_after_return=1"})
    return p.returncode, p.stdout, p.stderr


def row(folder, name, how, times, mistake=None):
    """What is wrong with a row, or None."""
    args, prints, says = ROWS[name]
    here = tempfile.mkdtemp(dir=folder)
    shutil.copy(os.path.join(ROOT, "tests", name.split()[0] + ".wave"), os.path.join(here, "row.wave"))
    program = built(here, "row", how, mistake)
    for _ in range(times):
        try:
            code, out, err = ran(program, args, FILES.get(name))
        except subprocess.TimeoutExpired:
            return "it did not end"
        said = err.partition(".wave:")[2].partition(": ")[2] if says else err
        if (code, out) != (101 if says else 0, prints) or says != (said if says.endswith("\n") else said[:len(says)]):
            return f"{code} {out[:100]!r} {err[:600]}"


def at_random(folder, seed, how, times, mistake=None):
    model = cores.Program(seed)
    here = tempfile.mkdtemp(dir=folder)
    with open(os.path.join(here, "random.wave"), "w") as f:
        f.write(model.text)
    program = built(here, "random", how, mistake)
    for _ in range(times):
        try:
            got = ran(program, [])
        except subprocess.TimeoutExpired:
            return "it did not end"
        if not model.fits(*got):
            return f"seed {seed}: {got[0]} {got[1][-200:]!r} {got[2][:600]}"
    shutil.rmtree(here)


SHARED = "#define WAVE_SHARED __attribute__((cleanup(wave_unshare), unused)) int shared = wave_share()"
# What is wrong, what is there, what stands there instead, the checks it is built with and the row that is run:
# `random` for random programs, and `waiting` for those of them that have an `await par for`.
MISTAKES = [
    ("the caller does not wait for the others", "  while (l->inside) pthread_cond_wait(&wave_hands.fewer, &wave_hands.lock);\n", "", "address,undefined", "random"),
    ("the caller leaves when an item has failed", "  while (l->inside) pthread_cond_wait", "  while (l->inside && l->failed == NONE_FAILED) pthread_cond_wait", "address,undefined", "random"),
    ("a helper counts itself in too late", "    l->inside++;\n", "    pthread_mutex_unlock(&wave_hands.lock);\n    usleep(100);\n    pthread_mutex_lock(&wave_hands.lock);\n    l->inside++;\n", "address,undefined", "random"),
    ("two hands take the same items", TAKE, "int64_t from = l->next;\n    l->next = from + run;", "address,undefined", "random"),
    ("the last item of a run is skipped", "l->count : from + run);", "l->count : from + run - (run > 4));", "address,undefined", "random"),
    ("an item after the last one is run", "l->count - from < run ? l->count : from + run", "from + run + (from + run == l->count)", "address,undefined", "run/par_for"),
    ("the last failure wins", "  return i < l->failed;", "  return true;", "address,undefined", "random"),
    ("an earlier item does not run once a later one failed", "if (loop->failed < i) return;", "if (loop->failed != NONE_FAILED) return;", "address,undefined", "run/par_for"),
    ("the error of a later item is not freed", "} else { drop$string(&ret.err); }", "}", "address,undefined", "run/par_for"),
    ("the error that makes room for an earlier one is not freed", "{ drop$string(&(*(string *)loop->error)); }", "{ }", "address,undefined", "run/par_for"),
    ("nobody is told when a helper is done", "if (!--l->inside) pthread_cond_broadcast(&wave_hands.fewer);", "--l->inside;", "address,undefined", "random"),
    ("a piece of joined lists begins with a whole list", "each[low].data + (at - j->from[low]), ", "each[low].data, ", "address,undefined", "run/joined"),
    ("lists are joined and freed at once", "  if (j.from[count] < WAVE_WORTH) wave_joins_copy(&copies, 0, copies.count); else wave_par(&copies);\n  wave_joins_free(each, count, size);\n", "  wave_joins_free(each, count, size);\n  wave_par(&copies);\n", "address,undefined", "run/joined"),
    ("the only list with elements is freed too", ", each[only].cap = 0;", ";", "address,undefined", "run/joined"),
    ("tasks share without a lock", SHARED, "#define WAVE_SHARED ((void)0)", "thread", "tasks/par"),
    ("the copies of a blob are counted without care", "((void)__atomic_fetch_add(n, 1, __ATOMIC_RELAXED))", "((void)++*(n))", "thread", "run/par_for"),
    ("allocations are counted without care", "static _Atomic int64_t wave_live;", "static int64_t wave_live;", "thread", "random"),
    ("threads take free blocks from one shelf", "static _Thread_local wave_shelves *wave_mine", "static wave_shelves *wave_mine", "as shipped", "run/par_for"),
    ("a handful of blocks is taken without the lock", "  wave_block *first = NULL, **end = &first;\n  pthread_mutex_lock(&wave_slabs.lock);", "  wave_block *first = NULL, **end = &first;\n  pthread_mutex_unlock(&wave_slabs.lock);", "as shipped", "run/par_for"),
    ("items put their lines together in one place", "static WAVE_OWN string wave_printed", "static string wave_printed", "thread", "random"),
    ("a helper keeps the room for its lines", "    wave_thread_over();\n    pthread_mutex_lock", "    pthread_mutex_lock", "address,undefined", "random"),
    ("a stack is reckoned with before it is there", "  if (!stack) return false;", "  if (!(stack + GUARD)) return false;", "no helper", "run/par_for"),
    ("two traps are told", "if (atomic_flag_test_and_set(&wave_said)) while (true) pause();", "usleep(20000);", "address,undefined", "run/par_traps all"),
    ("an item counts its calls from nothing", ".depth = depth", ".depth = 0", DEEP, "run/par_traps deep"),
    ("where the stack of a helper ends is not known", "  wave_helper_ends[which] = stack + GUARD;\n", "", "none", "run/par_large_frames"),
    ("a loop that is over stays on the list", "  *at = l->older;\n", "", "address,undefined", "random"),
    ("a thread with tasks keeps the room for its lines", "    wave_tasks_close(&g->x);\n  }\n  wave_thread_over();", "    wave_tasks_close(&g->x);\n  }", "address,undefined", "tasks/par_across"),
    ("a thread without a driver is counted", "    if (atomic_load(&g->start) == REFUSED_DRIVER) {", "    if (false) {", "fourth driver fails", "tasks/par_across"),
    ("a thread is given work before it is ready", "    while (atomic_load(&g->start) == STARTS) sched_yield();\n", "", LATE, "tasks/par_inner"),
    ("the threads leave no files for the program", "(int)WAVE_LEAST(most, wave_files(FOR_THREADS))", "most", "address,undefined", "tasks/par_files"),
    ("a cancelled read ends before its helper", "  if (!wave_call_end((wave_call *)w)) return;", "  wave_call_end((wave_call *)w);", "address,undefined", "tasks/cut_reads"),
    ("a cancel ends a wait that another thread has served", "        if (!waits) continue;\n", "", "address,undefined", "tasks/par_across"),
    ("channels have no lock", "  for (int tries = 0; atomic_exchange_explicit(l, 1, memory_order_acquire); tries++) {", "  for (int tries = 0; false; tries++) {", "address,undefined", "tasks/par_across"),
    ("a thread sleeps without another look at its inbox", "  bool more = atomic_load(&x->inbox);", "  bool more = false;", "address,undefined", "tasks/par_across"),
    ("nobody rings", "  if (asleep != AWAKE) wave_ring(to);\n", "", "address,undefined", "tasks/par_across"),
    ("who was rung counts as asleep", "atomic_store(&to->asleep, AWAKE), wave_threads.awake++;", "atomic_store(&to->asleep, AWAKE);", "address,undefined", "tasks/par_across"),
    ("other threads do not hear of a cancel", "if (call && !p->was_called) ", "if (false) ", "address,undefined", "tasks/par_across"),
    ("a part ends before its cancel is answered", "if (!p->has_ended || p->was_called != p->has_answered) return;", "if (!p->has_ended) return;", "address,undefined", "tasks/par_across"),
    ("nobody frees an offer that was withdrawn", "ACCEPTED)) return wave_free(p, 1, sizeof *p);", "ACCEPTED)) return;", "address,undefined", "waiting"),
    ("the caller does not wait for other threads", "if (f->waits || !f->of->parts) return DONE;", "return DONE;", "address,undefined", "tasks/par_across"),
    ("a channel is freed while it is emptied", " && !c->emptied; }", "; }", "address,undefined", "tasks/par_across"),
    ("a receiver goes on before its item is there", "wave_item_move(c, w->into, item, w->who->id), wave_serve(&c->receivers, HAPPENED);", "wave_serve(&c->receivers, HAPPENED), usleep(20), wave_item_move(c, w->into, item, w->who->id);", "address,undefined", "tasks/par_across"),
    ("what children say is read into one place", "static WAVE_OWN uint8_t piece[READS];", "static uint8_t piece[READS];", "thread", "net/crowd"),
    ("the list of all children has no lock", "  int status = 0;\n  pthread_mutex_lock(&wave_children.lock);\n", "  int status = 0;\n", "thread", "net/crowd"),
    ("a thread is freed while another looks whether to ring it", "  for (int i = 1; i < wave_threads.count; i++) pthread_join(((wave_guest *)wave_threads.all[i])->thread, NULL);\n  for (int i = 1; i < wave_threads.count; i++) {\n    wave_guest *g = (wave_guest *)wave_threads.all[i];\n", "  for (int i = 1; i < wave_threads.count; i++) {\n    wave_guest *g = (wave_guest *)wave_threads.all[i];\n    pthread_join(g->thread, NULL);\n", SLOW, "tasks/par_inner"),
    ("a folder is listed while another item goes on", "    else if (o != t && o->begun) return false;\n", "", FOLDERS, "tasks/par_folders"),
    ("a folder is listed while a task of the item goes on", "  if (!n || own != &n->s || ", "  if (!n || ", FOLDERS, "tasks/par_folders"),
    ("a folder is listed while a task beside the loop goes on", " || n->s.up != &x->visits.s : n->s.owner != &x->main || n->s.up != &x->top) return false;", " : n->s.owner != &x->main) return false;", FOLDERS, "tasks/par_folders"),
    ("who never waits does not hear that it is called off", "  wave_look(x);\n  wave_read_notes(x);\n", "  wave_look(x);\n", "address,undefined", "tasks/par_folders"),
    ("the failure of an item on another thread is not told", "    wave_send(p->home, &p->failed);\n", "", "address,undefined", "tasks/par_across"),
    ("a thread takes the room that another one's closure lent", "lent->owner == t->x && ", "", "thread", "tasks/par_await"),
    ("taking a mutex takes nothing", "static inline void wave_mutex_lock(wave_mutex *m) {\n", "static inline void wave_mutex_lock(wave_mutex *m) {\n  return;\n", "thread", "tasks/mutex_threads"),
    ("the next holder of a mutex may not see what the last one wrote", "&seen, 1, false, __ATOMIC_ACQUIRE", "&seen, 1, false, __ATOMIC_RELAXED", "thread", "tasks/mutex_threads"),
    ("giving a mutex back says nothing of what was written", "__atomic_exchange_n(m, 0, __ATOMIC_RELEASE)", "__atomic_exchange_n(m, 0, __ATOMIC_RELAXED)", "thread", "tasks/mutex_threads"),
    ("who wakes takes the mutex without another look", "  while (seen) {\n", "  if (seen) {\n", "thread", "tasks/mutex_threads"),
    ("nobody wakes who sleeps at a mutex", "__ATOMIC_RELEASE) == 2))", "__ATOMIC_RELEASE) == 3))", "address,undefined", "tasks/mutex_threads"),
    ("who wakes does not say that others may sleep", "    seen = __atomic_exchange_n(m, 2, __ATOMIC_ACQUIRE);\n  }", "    seen = __atomic_exchange_n(m, 1, __ATOMIC_ACQUIRE);\n  }", "address,undefined", "tasks/mutex_threads"),
    ("several mutexes are taken as they were written", "for (; k && (uintptr_t)all[k - 1] > (uintptr_t)m; k--)", "for (; k && false; k--)", "address,undefined", "tasks/mutex_threads"),
    ("a mutex that is there twice is taken twice", "if (all[i] == all[i - 1]) return false;", "if (false) return false;", "address,undefined", "tasks/mutex_threads"),
    ("only the first of several is given back", "for (int i = 0; i < n; i++) wave_mutex_unlock(all[i]);", "wave_mutex_unlock(all[0]);", "address,undefined", "tasks/mutex_threads"),
]


def everything(folder, first):
    wrong, count = [], 0
    with ThreadPoolExecutor(JOBS) as pool:
        rows = [(name, how) for name in ROWS for how in ONLY.get(name, SANITIZERS)]
        for (name, how), why in zip(rows, pool.map(lambda r: row(folder, *r, 5), rows)):
            wrong += [f"{name}, {how}: {why}"] if why else []
        seed, end = first, time.time() + SECONDS
        while time.time() < end and len(wrong) < 5:
            some = [(s, how) for s in range(seed, seed + 2 * JOBS) for how in SANITIZERS]
            wrong += filter(None, pool.map(lambda s: at_random(folder, *s, 3), some))
            seed, count = seed + 2 * JOBS, count + len(some)
    print(f"{len(rows)} rows and {count} random programs from seed {first}, {len(wrong)} wrong", *wrong, sep="\n")
    return wrong


def mistakes(folder):
    missed = []
    for mistake in MISTAKES:
        what, old, _, how, name = mistake
        why = None
        for seed in range(200):
            if name == "waiting" and "await par for" not in cores.Program(seed).text:
                continue
            if name not in ("random", "waiting"):
                why = row(folder, name, how, 10, mistake)
                break
            why = at_random(folder, seed, how, 5, mistake)
            if why:
                break
        print(f"{what}: {' '.join(why.split())[:200] if why else 'NOT NOTICED'}", flush=True)
        missed += [] if why else [what]
    return missed


if __name__ == "__main__":
    folder = tempfile.mkdtemp(prefix="wave_par_", dir=os.environ.get("TMPDIR"))
    try:
        sys.exit(bool(mistakes(folder) if sys.argv[1:] == ["mistakes"] else everything(folder, int(sys.argv[1]) if sys.argv[1:] else random.randrange(10**9))))
    finally:
        shutil.rmtree(folder)
