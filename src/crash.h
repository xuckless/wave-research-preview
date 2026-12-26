// What a program says when a signal ends it, copied behind the rest of its runtime.
//
// Wave checks nothing inside of C, so a crash in a program that calls C may come from there. This says what the stack shows
// about it, and no more. Two marks around each call of C note its addresses in a table, and a mark is no instruction. All of
// this runs inside of a signal handler: it asks for no memory, takes no lock of ours, writes with `write`, and ends in time.
// Afterwards the signal goes to whoever was to have it before, which leaves the exit code and the report of the system as they
// are.
//
// A program listens from its start. A library does once it is told to, in a process that belongs to somebody else: so it says
// nothing where the stack does not show the library, and whoever listened before may get the process over the crash.

#include <setjmp.h>
#include <sys/syscall.h>
#include <sys/time.h>

typedef struct { char *next, *end; } wave_words;
static void wave_spell(wave_words *w, const char *text) { while (*text && w->next < w->end) *w->next++ = *text++; }
static void wave_spell_number(wave_words *w, uint64_t n, unsigned base) {
  char digits[24], *first = digits + sizeof digits;
  for (*--first = 0; *--first = "0123456789abcdef"[n % base], n /= base;);
  wave_spell(w, first);
}
static void wave_spell_place(wave_words *w, wave_at at) {
  wave_spell(w, WAVE_PATH(at)), wave_spell(w, ":"), wave_spell_number(w, WAVE_LINE(at), 10), wave_spell(w, ":"), wave_spell_number(w, WAVE_COL(at), 10);
}
static void wave_spell_name(wave_words *w, const char *name) { wave_spell(w, "`"), wave_spell(w, name), wave_spell(w, "`"); }

/// The signals that say that a program went wrong, and what was to hear of each before.
static struct { int which; const char *name; struct sigaction before; } wave_crashes[] = {
  {.which = SIGSEGV, .name = "SIGSEGV"}, {.which = SIGBUS, .name = "SIGBUS"},
  {.which = SIGILL, .name = "SIGILL"}, {.which = SIGTRAP, .name = "SIGTRAP"},
  {.which = SIGFPE, .name = "SIGFPE"}, {.which = SIGABRT, .name = "SIGABRT"},
};
enum { CRASHES = sizeof wave_crashes / sizeof *wave_crashes };

/// Whether somebody sent the signal, and not the instruction that ran.
static bool wave_was_sent(int which, const siginfo_t *info, const ucontext_t *context) {
#if defined(__APPLE__) && defined(__arm64__)
  // The system fills in `si_code` as if the instruction had done it. The processor tells: 0x15 is a call of the system.
  bool memory = which == SIGSEGV || which == SIGBUS;
  return context->uc_mcontext->__es.__esr >> 26 == 0x15 || (memory && (uintptr_t)info->si_addr != context->uc_mcontext->__es.__far);
#elif defined(__APPLE__)
  return which == SIGABRT || ((which == SIGSEGV || which == SIGBUS) && (uintptr_t)info->si_addr != context->uc_mcontext->__es.__faultvaddr);
#else
  (void)which, (void)context;
  return info->si_code <= 0;
#endif
}
/// Whether this process sent it to itself, as `abort` does, and whoever tells of a crash before we do.
static bool wave_sent_here(const siginfo_t *info, const ucontext_t *context) {
#if defined(__APPLE__) && defined(__arm64__)
  // The system does not always say who it was. The thread is still in the call that sends.
  if (context->uc_mcontext->__es.__esr >> 26 == 0x15 && context->uc_mcontext->__ss.__x[16] == SYS___pthread_kill) return true;
#endif
  (void)context;
  return info->si_pid == getpid();
}
/// Whether the system knows the address that went wrong.
static bool wave_knows_address(int which, const siginfo_t *info) {
  if (which != SIGSEGV && which != SIGBUS) return false;
#ifdef __linux__
  // An address that no process can have comes without it.
  return info->si_code != SI_KERNEL;
#else
  return true;
#endif
}

#ifndef WAVE_WALKS
typedef struct { char none; } wave_walk;
static const wave_walk wave_walk_lost;
static void wave_walk_over(void) {}
static wave_walk wave_walk_of(const siginfo_t *info, ucontext_t *context) { (void)info, (void)context; return wave_walk_lost; }
static void wave_spell_where(wave_words *w, const wave_walk *walk) { (void)walk, wave_spell(w, wave_file); }
static void wave_spell_why(wave_words *w, const wave_walk *walk) { (void)walk, wave_spell(w, "\n    this program calls no C, so it is a mistake in `wave`"); }
static void wave_spell_full(wave_words *w, const wave_walk *walk) { (void)w, (void)walk; }
#else
#include <unwind.h>
#ifdef __APPLE__
#include <libunwind.h>
#endif

/// Each call of C in the program: where it is, the function that it is in, and what it calls.
typedef struct { wave_at at; const char *by, *name; const void *function; } wave_site;
static const wave_site *wave_sites;
/// Those with pointers among the C functions that Clang knows, as they are told. Empty if there are none.
static const char *wave_known;

/// A row of the table that the marks make: how far from it the mark is, and twice the number of the call, or 1 more behind it.
typedef struct { int32_t away, what; } wave_mark;
#ifdef __APPLE__
#define WAVE_SECTION(type, variable, segment, name) \
  extern type variable[] __asm__("section$start$" segment "$" name), variable##_end[] __asm__("section$end$" segment "$" name)
#define WAVE_MARKS "__DATA_CONST,w_marks" WAVE_WHOSE ",regular,live_support"
// A row with a name of its own stays only where its function does, for a linker that takes out what nobody needs.
#define WAVE_ROW "l_wave_mark%=:\n"
#define WAVE_SITES const
#else
// There may be no such section, as when nothing is called back.
#define WAVE_SECTION(type, variable, segment, name) \
  extern type variable[] __asm__("__start_" name) __attribute__((weak, visibility("hidden"))); \
  extern type variable##_end[] __asm__("__stop_" name) __attribute__((weak, visibility("hidden")))
#define WAVE_MARKS "w_marks" WAVE_WHOSE ",\"aR\",@progbits"
#define WAVE_ROW ""
// In a program at a fixed address, what may only be read has the address of a stub in the program for a function of a library.
#define WAVE_SITES __attribute__((section(".data.wave_sites")))
#endif
WAVE_SECTION(const wave_mark, wave_marks, "__DATA_CONST", "w_marks" WAVE_WHOSE);
/// The code of the functions by which Wave begins, on a thread or in an export, and of those that C calls back.
WAVE_SECTION(const char, wave_own_code, "__TEXT", WAVE_BEGINS);
WAVE_SECTION(const char, wave_back_code, "__TEXT", WAVE_BACK);
#define WAVE_WITHIN(p, section) ((p) > (uintptr_t)(section) && (p) <= (uintptr_t)(section##_end))
/// Stands right before and right behind a call of C, so that Clang neither makes one call of two nor gives up the frame for it.
#define WAVE_MARK(what) __asm__ volatile(".pushsection " WAVE_MARKS "\n.p2align 2\n" WAVE_ROW ".long 1f - .\n.long " #what "\n.popsection\n1:" ::)

/// The same around a function that Clang knows. It turns those into instructions and vectors and moves them out of loops, but not
/// past a mark. Under Apple's names it does not know them, so there nothing is lost.
#ifdef __APPLE__
#define WAVE_MARK_KNOWN WAVE_MARK
#else
#define WAVE_MARK_KNOWN(what) ((void)0)
#endif

/// What the innermost function on the stack that is known here says about the crash.
typedef enum {
  /// None is known, down to the first.
  NOWHERE,
  /// C that this program called.
  INSIDE_C,
  /// Code of Wave, on a thread that Wave made or in an export.
  INSIDE_WAVE,
  /// Code of Wave that C called back.
  BACK_IN_WAVE,
  /// The stack makes no sense, or is too long.
  UNKNOWN,
} wave_inside;
typedef struct {
  wave_inside inside;
  /// The call of C, for INSIDE_C.
  const wave_site *site;
#ifndef WAVE_LIBRARY
  /// The innermost function of Wave, where the system keeps names.
  const wave_function *function;
#endif
  /// Where the first frame goes on, and whether that is behind a call.
  uintptr_t pc;
  bool behind;
  /// How many frames it may still look at. A damaged stack can lead in a circle.
  int left;
} wave_walk;

static const wave_walk wave_walk_lost = {.inside = UNKNOWN};

/// How long the instruction is by which one calls.
#ifdef __x86_64__
enum { WAVE_CALL = 6 };
#else
enum { WAVE_CALL = 4 };
#endif
/// The call of C that goes on at `at`, or null. Clang knows that `abort` does not come back, and may leave out the mark behind
/// it. Then only what follows the call itself belongs to it.
static const wave_site *wave_call_at(uintptr_t at) {
  const wave_mark *before = NULL, *after = NULL;
  uintptr_t from = 0, to = UINTPTR_MAX;
  for (const wave_mark *m = wave_marks; m < wave_marks_end; m++) {
    uintptr_t p = (uintptr_t)m + (uintptr_t)(intptr_t)m->away;
    if (p < at && p >= from) before = m, from = p;
    if (p >= at && p < to) after = m, to = p;
  }
  bool whole = before && after && after->what == before->what + 1;
  return before && before->what % 2 == 0 && (whole || at - from <= WAVE_CALL) ? &wave_sites[before->what / 2] : NULL;
}
/// Looks at one frame, which goes on at `at`. Says whether that is enough.
static bool wave_frame(wave_walk *w, uintptr_t at) {
  if (!w->left--) { w->inside = UNKNOWN; return true; }
  // Where the crash itself was, no call is under way.
  if (w->behind && (w->site = wave_call_at(at))) { w->inside = INSIDE_C; return true; }
  w->behind = true;
#ifndef WAVE_LIBRARY
#ifdef __APPLE__
  if (!w->function) w->function = wave_function_at(at);
#endif
#endif
  if (WAVE_WITHIN(at, wave_back_code)) { w->inside = BACK_IN_WAVE; return true; }
  if (WAVE_WITHIN(at, wave_own_code)) { w->inside = INSIDE_WAVE; return true; }
  return false;
}

#ifdef __APPLE__
static uintptr_t wave_pc_of(const ucontext_t *context) {
#ifdef __arm64__
  return __darwin_arm_thread_state64_get_pc(context->uc_mcontext->__ss);
#else
  return context->uc_mcontext->__ss.__rip;
#endif
}
static void wave_walk_over(void) {}
/// From the registers at the crash, because the way through a signal leaves out the innermost function here. What jumped to
/// where no code is, or into a function in assembly that says nothing of its stack, is found by where that would return.
static void wave_walk_from(wave_walk *w, ucontext_t *context) {
  unw_context_t here;
  unw_cursor_t frame;
  int more = 0;
  for (int steps = 0; !steps; w->behind = true) {
    if (unw_getcontext(&here) || unw_init_local(&frame, &here)) { w->inside = UNKNOWN; return; }
#ifdef __arm64__
    uintptr_t sp = __darwin_arm_thread_state64_get_sp(context->uc_mcontext->__ss), back = __darwin_arm_thread_state64_get_lr(context->uc_mcontext->__ss);
    unw_set_reg(&frame, UNW_ARM64_FP, __darwin_arm_thread_state64_get_fp(context->uc_mcontext->__ss));
    unw_set_reg(&frame, UNW_ARM64_LR, back);
#else
    uintptr_t sp = context->uc_mcontext->__ss.__rsp, back = w->behind ? *(uintptr_t *)sp : 0;
    unw_set_reg(&frame, UNW_X86_64_RBP, context->uc_mcontext->__ss.__rbp);
    if (w->behind) sp += 8;
#endif
    unw_set_reg(&frame, UNW_REG_SP, sp);
    unw_set_reg(&frame, UNW_REG_IP, w->behind ? back : w->pc);
    bool last = w->behind;
    do {
      unw_word_t at = 0;
      unw_get_reg(&frame, UNW_REG_IP, &at);
      if (wave_frame(w, at)) return;
      more = unw_step(&frame);
      steps += last || more > 0;
    } while (more > 0);
  }
  if (more < 0) w->inside = UNKNOWN;
}
#else
// By number, since glibc gives the names only to C that asks for all of GNU.
enum { WAVE_SP = 15, WAVE_PC = 16 };
static uintptr_t wave_pc_of(const ucontext_t *context) {
#ifdef __x86_64__
  return (uintptr_t)context->uc_mcontext.gregs[WAVE_PC];
#else
  return context->uc_mcontext.pc;
#endif
}
static _Unwind_Reason_Code wave_walk_on(struct _Unwind_Context *frame, void *walk) {
  wave_walk *w = walk;
  uintptr_t at = _Unwind_GetIP(frame);
  // The first ones are those of the handler.
  if (w->pc && at != w->pc) return _URC_NO_REASON;
  w->pc = 0;
  return wave_frame(w, at) ? _URC_NORMAL_STOP : _URC_NO_REASON;
}
/// What the system noted, while the walk has something else in there.
static struct { ucontext_t *in; mcontext_t was; } wave_noted;
static void wave_walk_over(void) {
  if (wave_noted.in) wave_noted.in->uc_mcontext = wave_noted.was;
  wave_noted.in = NULL;
}
static void wave_walk_from(wave_walk *w, ucontext_t *context) {
  // The way through a signal leads over what the system noted, so a jump to where no code is can be taken back in there.
  const mcontext_t noted = wave_noted.was = context->uc_mcontext;
  wave_noted.in = context;
#ifdef __x86_64__
  if (w->behind) context->uc_mcontext.gregs[WAVE_PC] = *(long long *)noted.gregs[WAVE_SP], context->uc_mcontext.gregs[WAVE_SP] += 8;
#else
  if (w->behind) context->uc_mcontext.pc = noted.regs[30];
#endif
  w->pc = wave_pc_of(context);
  _Unwind_Backtrace(wave_walk_on, w);
  wave_walk_over();
  if (w->pc) w->inside = UNKNOWN;
}
#endif

static wave_walk wave_walk_of(const siginfo_t *info, ucontext_t *context) {
  uintptr_t pc = wave_pc_of(context);
  // After a jump to where no code is, whoever jumped is the first that makes sense.
  bool jumped = (info->si_signo == SIGSEGV || info->si_signo == SIGBUS) && (uintptr_t)info->si_addr == pc;
  wave_walk walk = {.pc = pc, .behind = jumped, .left = 1 << 15};
  wave_walk_from(&walk, context);
  return walk;
}

#ifdef __APPLE__
/// The file that the system has loaded a function from, or null when that is the program itself.
static const char *wave_library_of(const void *function) {
  Dl_info in, ours;
  return dladdr(function, &in) && dladdr(wave_crashes, &ours) && in.dli_fbase != ours.dli_fbase ? in.dli_fname : NULL;
}
#else
/// The file at `p`, by the list of all that is mapped: FROM-TO in hexadecimal, some more, and the path. `dladdr` takes a lock.
static const char *wave_file_at(uintptr_t p, char *line, size_t room) {
  char piece[1024];
  size_t at = 0;
  int f = open("/proc/self/maps", O_RDONLY | O_CLOEXEC);
  for (ssize_t n; f >= 0 && (n = read(f, piece, sizeof piece)) > 0;) for (ssize_t i = 0; i < n; i++) {
    if (piece[i] != '\n') { if (at < room - 1) line[at++] = piece[i]; continue; }
    line[at] = 0, at = 0;
    uintptr_t ends[2] = {0};
    const char *c = line;
    for (int k = 0; k < 2; k++, c++) for (; *c && *c != '-' && *c != ' '; c++) ends[k] = ends[k] << 4 | (uintptr_t)(*c <= '9' ? *c - '0' : *c - 'a' + 10);
    if (p >= ends[0] && p < ends[1]) { close(f); return strchr(c, '/'); }
  }
  if (f >= 0) close(f);
  return NULL;
}
static const char *wave_library_of(const void *function) {
  static char in[4096 + 128], ours[sizeof in];
  const char *file = wave_file_at((uintptr_t)function, in, sizeof in), *own = wave_file_at((uintptr_t)wave_crashes, ours, sizeof ours);
  return file && own && strcmp(file, own) ? file : NULL;
}
#endif

static void wave_spell_where(wave_words *w, const wave_walk *walk) {
  if (walk->inside == INSIDE_C) wave_spell_place(w, walk->site->at);
  else wave_spell(w, wave_file);
}
static void wave_spell_site(wave_words *w, const wave_site *s) {
  if (*s->by) wave_spell(w, " "), wave_spell_name(w, s->by), wave_spell(w, " calls ");
  else wave_spell(w, " this calls ");
  wave_spell_name(w, s->name);
  const char *path = wave_library_of(s->function), *name = path ? strrchr(path, '/') : NULL;
  if (path) wave_spell(w, " of "), wave_spell(w, name ? name + 1 : path);
  wave_spell(w, " here");
}
#ifndef WAVE_LIBRARY
static void wave_spell_full(wave_words *w, const wave_walk *walk) {
  if (walk->inside == INSIDE_C) wave_spell(w, "\n    inside of C:"), wave_spell_site(w, walk->site);
}
#endif

/// Who may be behind a crash in code of Wave.
#ifdef WAVE_LIBRARY
#define WAVE_MAYBE "whoever calls this library, or the C that it calls,"
#else
#define WAVE_MAYBE "the program calls C too, which"
#endif
/// What is said of each, and what may be behind it. A library says nothing of the first and the last.
static const char *const wave_insides[][2] = {
  [NOWHERE] = {"no function of Wave is on the stack. C made this thread, hides who called it, or damaged the stack", "Wave checks nothing in C"},
  [INSIDE_C] = {"inside of C:", "Wave checks nothing in there"},
  [INSIDE_WAVE] = {"in code of Wave, and not inside of C that it called", WAVE_MAYBE " may have damaged memory before. If not, this is a mistake in `wave`"},
  [BACK_IN_WAVE] = {"in code of Wave that C has called back", "C may have given it what is not there, or damaged memory before. If not, this is a mistake in `wave`"},
  [UNKNOWN] = {"inside of C or of Wave. The stack does not say which, and may be damaged", "Wave checks nothing in C, and C may have damaged memory"},
};
static void wave_spell_why(wave_words *w, const wave_walk *walk) {
  wave_spell(w, "\n    "), wave_spell(w, wave_insides[walk->inside][0]);
  if (walk->inside == INSIDE_C) wave_spell_site(w, walk->site);
#ifndef WAVE_LIBRARY
  if ((walk->inside == INSIDE_WAVE || walk->inside == BACK_IN_WAVE) && walk->function) {
    wave_spell(w, ": in "), wave_spell_name(w, walk->function->name), wave_spell(w, " at "), wave_spell_place(w, walk->function->at), wave_spell(w, ", or in what it calls");
  }
#endif
#ifndef __APPLE__
  if ((walk->inside == INSIDE_WAVE || walk->inside == BACK_IN_WAVE) && *wave_known) wave_spell(w, "\n    or in one of these of C, which Clang builds in: "), wave_spell(w, wave_known);
#endif
  wave_spell(w, "\n    "), wave_spell(w, wave_insides[walk->inside][1]), wave_spell(w, "\n    `wave build --sanitize` looks for what C does wrong");
}
#endif

/// The signal that is being told, and the thread that does it, or zero.
static struct { _Atomic uintptr_t by; _Atomic int which; } wave_dying;

/// C may have written over the stack, or over what is known of its calls. The first crash that follows from this leads back here.
static struct { atomic_bool on; sigjmp_buf back; } wave_trying;
static void wave_try_again(void) {
  if (atomic_exchange(&wave_trying.on, false)) siglongjmp(wave_trying.back, 1);
}

/// Ends the program as if nobody had listened.
static void wave_end_with(int which) {
  signal(which, SIG_DFL);
  sigset_t it;
  sigemptyset(&it), sigaddset(&it, which);
  raise(which);
  pthread_sigmask(SIG_UNBLOCK, &it, NULL);
  _Exit(128 + which);
}
/// Whoever holds what the system needs to say more, the program ends.
static void wave_too_late(int alarm) {
  (void)alarm;
  int which = atomic_load(&wave_dying.which);
#ifndef WAVE_LIBRARY
  int row = 0;
  while (wave_crashes[row].which != which) row++;
  char text[1024];
  wave_words w = {text, text + sizeof text};
  wave_spell(&w, wave_file), wave_spell(&w, ": crash: "), wave_spell(&w, wave_crashes[row].name), wave_spell(&w, "\n");
  (void)!write(2, text, (size_t)(w.next - text));
#endif
  wave_end_with(which);
}
/// Somebody else may use that alarm. They have it back afterwards.
typedef struct { struct sigaction heard; struct itimerval left; } wave_alarm;
static void wave_hurry(wave_alarm *theirs) {
  struct sigaction act = {.sa_handler = wave_too_late};
  sigaction(SIGALRM, &act, &theirs->heard);
  sigset_t it;
  sigemptyset(&it), sigaddset(&it, SIGALRM);
  pthread_sigmask(SIG_UNBLOCK, &it, NULL);
  setitimer(ITIMER_REAL, &(struct itimerval){.it_value.tv_sec = 5}, &theirs->left);
}
static void wave_in_time(const wave_alarm *theirs) {
  setitimer(ITIMER_REAL, &(struct itimerval){0}, NULL);
  sigaction(SIGALRM, &theirs->heard, NULL);
  setitimer(ITIMER_REAL, &theirs->left, NULL);
}

/// Gives the signal to whoever listened before, as the system would have. They may go on from there.
static void wave_pass_on(struct sigaction *before, int which, siginfo_t *info, void *context) {
  struct sigaction to = *before;
  if (to.sa_flags & SA_RESETHAND) *before = (struct sigaction){.sa_handler = SIG_DFL};
  if (!(to.sa_flags & SA_NODEFER)) sigaddset(&to.sa_mask, which);
  pthread_sigmask(SIG_BLOCK, &to.sa_mask, NULL);
  if (to.sa_flags & SA_SIGINFO) to.sa_sigaction(which, info, context);
  else to.sa_handler(which);
}

static void wave_fault(int which, siginfo_t *info, void *context) {
  int row = 0;
  while (wave_crashes[row].which != which) row++;
  struct sigaction *before = &wave_crashes[row].before;
  bool sent = wave_was_sent(which, info, context), heard = before->sa_handler != SIG_DFL && before->sa_handler != SIG_IGN;
  if (sent && before->sa_handler == SIG_IGN) return;
  // One that came from outside, or nobody knows from where, says nothing about the program.
  if (!sent || wave_sent_here(info, context)) {
    uintptr_t mine = (uintptr_t)pthread_self(), who = 0;
    while (!atomic_compare_exchange_strong(&wave_dying.by, &who, mine)) {
      if (who == mine) wave_try_again(), wave_end_with(atomic_load(&wave_dying.which));
      // The first one tells, and most often ends the program.
      who = 0, nanosleep(&(struct timespec){0, 1000000}, NULL);
    }
    atomic_store(&wave_dying.which, which);
    wave_alarm theirs;
#ifndef WAVE_LIBRARY
    const uint8_t *end = !sent && (which == SIGSEGV || which == SIGBUS) ? wave_full_at(info->si_addr) : NULL;
    if (end) {
      wave_last_words();
      // Another thread may be printing, and not go on.
      if (!ftrylockfile(stdout)) fflush(stdout);
    }
#endif
    wave_hurry(&theirs);
    bool lost = sigsetjmp(wave_trying.back, 1);
    if (lost) wave_walk_over();
    else atomic_store(&wave_trying.on, true);
    char text[2048];
    wave_words w = {text, text + sizeof text - 1};
    const wave_walk walk = lost ? wave_walk_lost : wave_walk_of(info, context);
#ifdef WAVE_LIBRARY
    bool tells = walk.inside != NOWHERE && walk.inside != UNKNOWN;
#else
    const wave_function *f = end && !lost ? wave_culprit(context, end) : NULL;
    bool tells = !end;
    if (end) {
      if (f) wave_spell_place(&w, f->at);
      else wave_spell_where(&w, &walk);
      wave_spell(&w, ": trap: the stack is full");
      if (f) wave_spell(&w, ", in "), wave_spell_name(&w, f->name);
      wave_spell_full(&w, &walk);
    }
#endif
    if (tells) {
      wave_spell_where(&w, &walk);
      wave_spell(&w, ": crash: "), wave_spell(&w, wave_crashes[row].name);
      if (!sent && wave_knows_address(which, info)) wave_spell(&w, " at the address 0x"), wave_spell_number(&w, (uintptr_t)info->si_addr, 16);
      wave_spell_why(&w, &walk);
    }
    atomic_store(&wave_trying.on, false);
    wave_in_time(&theirs);
    if (w.next > text) *w.next++ = '\n', (void)!write(2, text, (size_t)(w.next - text));
#ifndef WAVE_LIBRARY
#ifdef WAVE_PROC
    if (end) wave_children_end();
#endif
    if (end) _Exit(TRAPPED);
#endif
    // Otherwise the program ends now, and no other thread has to say the same.
    if (heard) atomic_store(&wave_dying.by, 0);
  }
  if (heard) return wave_pass_on(before, which, info, context);
  // What an instruction did, it does again when this returns. Anything else has to be sent again, and arrives then.
  sigaction(which, before, NULL);
#ifdef __x86_64__
  sent |= which == SIGTRAP;
#endif
  if (!sent && which != SIGABRT) return;
  sigset_t it;
  sigemptyset(&it), sigaddset(&it, which);
  pthread_sigmask(SIG_BLOCK, &it, NULL);
  raise(which);
}
/// From here on this program says why it crashes. Another signal may come while it does, if the stack is damaged.
static void wave_listen(void) {
  struct sigaction act = {.sa_sigaction = wave_fault, .sa_flags = SA_SIGINFO | SA_ONSTACK | SA_NODEFER};
  for (int i = 0; i < CRASHES; i++) {
    // Another thread may crash in between.
    sigaction(wave_crashes[i].which, NULL, &wave_crashes[i].before);
    sigaction(wave_crashes[i].which, &act, NULL);
  }
}
#ifdef WAVE_LIBRARY
/// Once is enough: whoever listens after that has this library behind them, and would be asked twice.
static void wave_tell_crashes(void) {
#if !__has_feature(address_sanitizer)
  static wave_first once = WAVE_FIRST;
  wave_once(&once, wave_listen);
#endif
}
#endif
