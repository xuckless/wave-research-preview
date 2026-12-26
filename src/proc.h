// Children of `proc`, copied below what they stand on into programs that start any. src/interp/proc.rs is the same in the
// interpreter.
//
// A child's pipes and its process hang in one kqueue, or on Linux in one epoll with a pidfd, and the driver waits for the
// number of that by one READABLE. Whatever wakes it, each pipe is then tried once, without waiting. So `read`, `wait` and
// `run` all feed the child and take what it says, and neither side can wait for the other for ever.
//
// In a `test` no process starts: what `proc.pretend` made up is played on simulated time.

/// The variants of `proc_err` and `stream` in `std.wave`, in order.
enum { PROC_NOT_FOUND, PROC_DENIED, PROC_NO_DIRECTORY, PROC_BAD_TEXT, PROC_EXHAUSTED, PROC_TOO_MUCH, PROC_IO_FAILED };
enum { STREAM_NOTHING, STREAM_INHERIT, STREAM_PIPE };
/// Errors as in net.h: a number of the system, or a variant of our own.
#define PROC_ERR(E, code) ((E){.tag = wave_proc_tag(code), .as.v6._0 = (code)})

static uint8_t wave_proc_tag(int code) {
  if (code >= WAVE_NET(0)) return (uint8_t)(code - WAVE_NET(0));
  switch (code) {
    case ENOENT: case ENOTDIR: return PROC_NOT_FOUND;
    case EACCES: case EPERM: return PROC_DENIED;
    case EAGAIN: case EMFILE: case ENFILE: case ENOMEM: return PROC_EXHAUSTED;
    default: return PROC_IO_FAILED;
  }
}

// ---- what is to be started

/// A `command` without the types of the program. Two are equal if all of this is.
typedef struct {
  string words;             // the program, its arguments, its folder and its variables by name, each with a zero byte behind it
  string input;
  int64_t args, vars, most;
  bool in_folder, clean, bad; // `bad`: a zero byte, or a variable that no system can have
  uint8_t streams[2];
} wave_command;
typedef struct { str name, value; } wave_variable;

static void wave_word(wave_command *c, str word, uint8_t end) {
  c->bad |= word.len && memchr(word.data, 0, (size_t)word.len);
  string_push(&c->words, word);
  string_push(&c->words, (str){&end, 1});
}
static int wave_variable_order(const void *a, const void *b) {
  str x = ((const wave_variable *)a)->name, y = ((const wave_variable *)b)->name;
  int by = memcmp(x.data, y.data, (size_t)(x.len < y.len ? x.len : y.len));
  return by ? by : (x.len > y.len) - (x.len < y.len);
}
static wave_command wave_command_new(string program, const string *args, int64_t count, const string *folder, bool clean, str input, uint8_t out, uint8_t error, int64_t most) {
  wave_command c = {.words = string_empty, .input = string_copy(input), .args = count, .most = most, .in_folder = folder, .clean = clean, .streams = {out, error}};
  wave_word(&c, str_of(program), 0);
  for (int64_t i = 0; i < count; i++) wave_word(&c, str_of(args[i]), 0);
  if (folder) wave_word(&c, str_of(*folder), 0);
  return c;
}
/// Uses up `all`, which has room for `count` or is null.
static void wave_command_variables(wave_command *c, wave_variable *all, int64_t count) {
  if (count) qsort(all, (size_t)count, sizeof *all, wave_variable_order);
  for (int64_t i = 0; i < count; i++) {
    c->bad |= !wave_env_named(all[i].name);
    wave_word(c, all[i].name, '=');
    wave_word(c, all[i].value, 0);
  }
  c->vars = count;
  if (all) wave_free(all, count, sizeof *all);
}
/// Declares `C` as what the `command` at `FROM` says.
#define WAVE_COMMAND(C, FROM, AT) \
  if (UNLIKELY((FROM)->f_most < 0)) wave_trap(AT, "`most` of a command is %lld bytes", (long long)(FROM)->f_most); \
  WAVE_OUTSIDE(t); \
  wave_command C = wave_command_new((FROM)->f_program, (FROM)->f_args.data, (FROM)->f_args.len, (FROM)->f_dir.tag ? &(FROM)->f_dir.as.v1._0 : NULL, \
                                    (FROM)->f_clean, (str){(FROM)->f_stdin.data, (FROM)->f_stdin.len}, (FROM)->f_stdout.tag, (FROM)->f_stderr.tag, (FROM)->f_most); \
  { \
    wave_variable *all = (FROM)->f_env.live ? wave_alloc((FROM)->f_env.live, sizeof *all) : NULL; \
    int64_t count = 0; \
    for (int64_t i = 0; i < (FROM)->f_env.len; i++) \
      if ((FROM)->f_env.data[i].live) all[count++] = (wave_variable){str_of((FROM)->f_env.data[i].key), str_of((FROM)->f_env.data[i].value)}; \
    wave_command_variables(&C, all, count); \
  } \
  WAVE_INSIDE(t);
static void wave_command_drop(wave_command *c) { string_drop(&c->words), string_drop(&c->input); }

// ---- a child

/// EXITED and KILLED_BY are the variants of `ending`, in order.
typedef struct { enum { EXITED, KILLED_BY } how; int64_t with; } wave_ending;

typedef struct wave_child {
#ifdef WAVE_IO
  wave_call call;           // comes first: a helper thread starts it, as that blocks
  struct wave_child *next;  // among all that run
  wave_net *of;             // what waits for it to be started
  bool starts;
  pid_t pid;
  int watch, process, in, out[2]; // -1 where there is none, or none any more. `process` is only on Linux
  int64_t left[2];          // once it has ended: what still lies in its pipes
  int64_t fed;
  bool ended, killed, off;  // `off`: nobody wants to know how it ends
#endif
  uint64_t due;             // when a made up one ends
  int error;                // as in `wave_net`
  int last;                 // which output had a turn
  string got[2];            // what came and nobody has yet
  wave_ending ending;
  wave_command command;
} wave_child;

static wave_child *wave_child_new(const wave_command *command) {
  wave_child *c = wave_alloc(1, sizeof *c);
  *c = (wave_child){.got = {string_empty, string_empty}, .command = *command};
#ifdef WAVE_IO
  c->watch = c->process = c->in = c->out[0] = c->out[1] = -1;
#endif
  return c;
}
static void wave_child_free(wave_child *c) {
#ifdef WAVE_IO
  // A grandchild may still hold the other ends.
  for (int i = 0; i < 2; i++) if (c->out[i] >= 0) close(c->out[i]);
#endif
  string_drop(&c->got[0]), string_drop(&c->got[1]);
  wave_command_drop(&c->command);
  wave_free(c, 1, sizeof *c);
}
/// The same where a program goes on without it.
static void wave_child_done(task *t, wave_child *c) {
  WAVE_HAD(t, A_CHILD, .child = c);
  WAVE_OUTSIDE(t);
  wave_child_free(c);
  WAVE_INSIDE(t);
}
/// The output whose turn it is among those with something in `got`, or -1.
static int wave_child_says(const wave_child *c) {
  int next = !c->last;
  return c->got[next].len ? next : c->got[!next].len ? !next : -1;
}
/// Hands the first `count` bytes of an output to a `read`.
static void wave_child_piece(wave_net *n, wave_child *c, int which, int64_t count) {
  string *got = &c->got[which];
  n->fd = c->last = which;
  if (count == got->len) { n->read = *got, *got = string_empty; return; }
  n->read = string_copy((str){got->data, count});
  memmove(got->data, got->data + count, (size_t)(got->len - count));
  got->data[got->len -= count] = 0;
}

#ifdef WAVE_IO
// ---- starting one

#ifdef __APPLE__
#include <sys/event.h>
#include <sys/ioctl.h>
#else
#include <sys/epoll.h>
#include <sys/ioctl.h>
#include <sys/syscall.h>
#if !defined __GLIBC__ || !__GLIBC_PREREQ(2, 34)
#error "`proc` needs glibc 2.34 or later: only there can a child be started without what else this program has open"
#endif
#endif
#include <spawn.h>
extern char **environ;

/// All that run, for a trap to end. Whoever waits for the end of one holds the lock, so a number in here is always that of a
/// child of ours. The system takes a while to start one, so that is only counted here, and several start at once.
static struct { pthread_mutex_t lock; pthread_cond_t none_starts; wave_child *first; int starting; bool over; } wave_children = {.lock = PTHREAD_MUTEX_INITIALIZER, .none_starts = PTHREAD_COND_INITIALIZER, .starting = 0};
/// A trap is the last thing that happens, so nothing may start after it: the lock is kept. What starts already is ended as
/// well, unless the system takes over a second for it, as it may for a program on a disk that does not answer.
static void wave_children_end(void) {
  pthread_mutex_lock(&wave_children.lock);
  wave_children.over = true;
  struct timespec until;
  clock_gettime(CLOCK_REALTIME, &until), until.tv_sec++;
  while (wave_children.starting && !pthread_cond_timedwait(&wave_children.none_starts, &wave_children.lock, &until));
  for (wave_child *c = wave_children.first; c; c = c->next) kill(c->pid, SIGKILL);
  for (wave_child *c = wave_children.first; c; c = c->next) while (waitpid(c->pid, NULL, 0) < 0 && errno == EINTR);
}
static void wave_child_kill(wave_child *c) { if (!c->ended && !c->killed) c->killed = true, kill(c->pid, SIGKILL); }
/// Closes all but its outputs.
static void wave_child_deaf(wave_child *c) {
  if (c->in >= 0) close(c->in);
  if (c->process >= 0) close(c->process);
  if (c->watch >= 0) close(c->watch);
  c->in = c->process = c->watch = -1;
}
/// It has ended, or does so now.
static void wave_child_collect(wave_child *c) {
  int status = 0;
  pthread_mutex_lock(&wave_children.lock);
  while (waitpid(c->pid, &status, 0) < 0 && errno == EINTR);
  wave_child **at = &wave_children.first;
  while (*at != c) at = &(*at)->next;
  *at = c->next;
  pthread_mutex_unlock(&wave_children.lock);
  c->ended = true;
  c->ending = WIFEXITED(status) ? (wave_ending){EXITED, WEXITSTATUS(status)} : (wave_ending){KILLED_BY, WTERMSIG(status)};
  // What a grandchild says from now on is not the child's.
  for (int i = 0, left; i < 2; i++) c->left[i] = c->out[i] >= 0 && !ioctl(c->out[i], FIONREAD, &left) ? left : 0;
  wave_child_deaf(c);
}

/// The file that a program's name means, or null with the reason. A part of PATH that is empty or not absolute would mean
/// whatever folder one happens to be in, so it is passed over.
static char *wave_program_at(const char *name, int *why) {
  char *path = NULL;
  if (strchr(name, '/')) {
    if (*name == '/') return wave_check(strdup(name));
    char *here = getcwd(NULL, 0);
    if (!here) return *why = errno, NULL;
    if (asprintf(&path, "%s/%s", here, name) < 0) wave_trap(0, "out of memory");
    return free(here), path;
  }
  *why = ENOENT;
  const char *at = *name ? getenv("PATH") : NULL;
  for (size_t len; at; at = at[len] ? at + len + 1 : NULL) {
    len = strcspn(at, ":");
    if (*at != '/') continue;
    if (asprintf(&path, "%.*s/%s", (int)len, at, name) < 0) wave_trap(0, "out of memory");
    struct stat s;
    bool there = !stat(path, &s) && S_ISREG(s.st_mode);
    if (there && !access(path, X_OK)) return path;
    if (there || errno == EACCES) *why = EACCES;
    free(path);
  }
  return NULL;
}
/// Never 0, 1 or 2, which are the child's own, and nothing that another child would get.
static int wave_kept_from_children(int fd) {
  if (fd < 0) return fd;
  int high = fcntl(fd, F_DUPFD_CLOEXEC, 3), why = errno;
  close(fd);
  return errno = why, high;
}
static bool wave_pipe(int ends[2]) {
#ifdef __APPLE__
  // Between this and the next line another child may start. It still gets nothing: see POSIX_SPAWN_CLOEXEC_DEFAULT.
  if (pipe(ends)) return ends[0] = ends[1] = -1, false;
#else
  // The wrapper in glibc wants _GNU_SOURCE around everything.
  if (syscall(SYS_pipe2, ends, O_CLOEXEC)) return ends[0] = ends[1] = -1, false;
#endif
  for (int i = 0; i < 2; i++) ends[i] = wave_kept_from_children(ends[i]);
  return ends[0] >= 0 && ends[1] >= 0;
}

/// `theirs` is what the child gets as 0, 1 and 2, and -1 where it gets ours.
static int wave_child_spawn_with(wave_child *c, const char *path, const char *folder, char **args, char **vars, const int theirs[3]) {
  posix_spawn_file_actions_t files;
  posix_spawnattr_t how;
  if (posix_spawn_file_actions_init(&files) || posix_spawnattr_init(&how)) return ENOMEM;
  short flags = POSIX_SPAWN_SETSIGMASK | POSIX_SPAWN_SETSIGDEF;
  sigset_t none, ours;
  // This program ignores SIGPIPE, and whoever started it may have it ignore the end of a child.
  sigemptyset(&none), sigemptyset(&ours), sigaddset(&ours, SIGPIPE), sigaddset(&ours, SIGCHLD);
  int code = 0;
  for (int i = 0; !code && i < 3; i++) {
    if (theirs[i] >= 0) code = posix_spawn_file_actions_adddup2(&files, theirs[i], i);
#ifdef __APPLE__
    else code = posix_spawn_file_actions_addinherit_np(&files, i);
#endif
  }
  if (!code && folder) code = posix_spawn_file_actions_addchdir_np(&files, folder);
#ifdef __APPLE__
  flags |= POSIX_SPAWN_CLOEXEC_DEFAULT;
#else
  if (!code) code = posix_spawn_file_actions_addclosefrom_np(&files, 3);
#endif
  if (!code) code = posix_spawnattr_setflags(&how, flags);
  if (!code) code = posix_spawnattr_setsigmask(&how, &none);
  if (!code) code = posix_spawnattr_setsigdefault(&how, &ours);
  pthread_mutex_lock(&wave_children.lock);
  // The system forgets how a child ended whose end is ignored.
  struct sigaction now;
  if (!sigaction(SIGCHLD, NULL, &now) && (now.sa_handler == SIG_IGN || now.sa_flags & SA_NOCLDWAIT)) signal(SIGCHLD, SIG_DFL);
  while (wave_children.over) pthread_cond_wait(&wave_children.none_starts, &wave_children.lock);
  wave_children.starting++;
  pthread_mutex_unlock(&wave_children.lock);
  if (!code) code = posix_spawn(&c->pid, path, &files, &how, args, vars);
  pthread_mutex_lock(&wave_children.lock);
  if (!--wave_children.starting) pthread_cond_broadcast(&wave_children.none_starts);
  if (!code) c->next = wave_children.first, wave_children.first = c;
  pthread_mutex_unlock(&wave_children.lock);
  posix_spawn_file_actions_destroy(&files);
  posix_spawnattr_destroy(&how);
  return code;
}

static bool wave_watches(wave_child *c, int fd, bool room) {
#ifdef __APPLE__
  struct kevent e;
  EV_SET(&e, fd, room ? EVFILT_WRITE : EVFILT_READ, EV_ADD, 0, 0, NULL);
  return !kevent(c->watch, &e, 1, NULL, 0, NULL);
#else
  return !epoll_ctl(c->watch, EPOLL_CTL_ADD, fd, &(struct epoll_event){.events = room ? EPOLLOUT : EPOLLIN, .data.fd = fd});
#endif
}
/// Opens all that is needed to hear of it, before it starts: one that has started must not fail for want of a file, or
/// whoever tries again runs it twice.
static bool wave_child_watch(wave_child *c) {
#ifdef __APPLE__
  if ((c->watch = kqueue()) < 0) return false;
  fcntl(c->watch, F_SETFD, FD_CLOEXEC);
#else
  // The number that `wave_child_heard` needs is only known then, so this keeps a place for it.
  if ((c->watch = epoll_create1(EPOLL_CLOEXEC)) < 0 || (c->process = open("/dev/null", O_RDONLY | O_CLOEXEC)) < 0) return false;
#endif
  for (int i = 0; i < 2; i++) if (c->out[i] >= 0 && !wave_watches(c, c->out[i], false)) return false;
  return c->in < 0 || wave_watches(c, c->in, true);
}
/// Whether its end will wake whoever waits.
static bool wave_child_heard(wave_child *c) {
#ifdef __APPLE__
  struct kevent e;
  EV_SET(&e, c->pid, EVFILT_PROC, EV_ADD, NOTE_EXIT, 0, NULL);
  if (!kevent(c->watch, &e, 1, NULL, 0, NULL)) return true;
  if (errno != ESRCH) return false;
  // It has ended already.
  wave_child_collect(c);
  return true;
#else
  close(c->process);
  // Another thread may take that place at this very moment. The child runs already, so this waits until a file is free again.
  for (int tries = 0; (c->process = (int)syscall(SYS_pidfd_open, c->pid, 0)) < 0 && (errno == EMFILE || errno == ENFILE) && tries < 1000; tries++) usleep(1000);
  return c->process >= 0 && wave_watches(c, c->process, false);
#endif
}

/// On a helper thread. Leaves a child that runs, or `error` and nothing open.
static void wave_child_spawn(void *p) {
  wave_child *c = p;
  wave_command *m = &c->command;
  char *word = (char *)m->words.data, *path = NULL, *folder = NULL;
  struct stat s;
  int64_t ours = 0;
  if (!m->clean) while (environ && environ[ours]) ours++;
  // The arguments behind the program, and the variables behind those, with a null after each.
  char **args = wave_check(calloc((size_t)(m->args + ours + m->vars) + 3, sizeof *args)), **vars = args + m->args + 2, **var = vars;
  for (int64_t i = 0; i <= m->args; i++) args[i] = word, word += strlen(word) + 1;
  if (m->in_folder) folder = word, word += strlen(word) + 1;
  for (int64_t i = 0; i < m->vars; i++) *var++ = word, word += strlen(word) + 1;
  for (int64_t i = 0; i < ours; i++) {
    bool replaced = false;
    for (int64_t k = 0; !replaced && k < m->vars; k++) replaced = !strncmp(environ[i], vars[k], strcspn(vars[k], "=") + 1);
    if (!replaced) *var++ = environ[i];
  }
  int near[3] = {-1, -1, -1}, theirs[3] = {-1, -1, -1}, code = 0;
  if (folder && stat(folder, &s)) code = errno == EACCES ? EACCES : WAVE_NET(PROC_NO_DIRECTORY);
  else if (folder && !S_ISDIR(s.st_mode)) code = WAVE_NET(PROC_NO_DIRECTORY);
  if (!code) path = wave_program_at(args[0], &code);
  if (path) code = 0;
  for (int i = 0; !code && i < 3; i++) {
    if (i && m->streams[i - 1] == STREAM_INHERIT) continue;
    if (i ? m->streams[i - 1] == STREAM_NOTHING : !m->input.len) {
      if ((theirs[i] = wave_kept_from_children(open("/dev/null", O_RDWR | O_CLOEXEC))) < 0) code = errno;
      continue;
    }
    int ends[2];
    if (!wave_pipe(ends)) code = errno;
    near[i] = ends[!i], theirs[i] = ends[!!i];
    if (!code && fcntl(near[i], F_SETFL, O_NONBLOCK)) code = errno;
  }
  c->in = near[0], c->out[0] = near[1], c->out[1] = near[2];
  if (!code && !wave_child_watch(c)) code = errno;
  if (!code) code = wave_child_spawn_with(c, path, folder, args, vars, theirs);
  for (int i = 0; i < 3; i++) if (theirs[i] >= 0) close(theirs[i]);
  if (!code && !wave_child_heard(c)) code = errno, kill(c->pid, SIGKILL), wave_child_collect(c);
  free(path), free(args);
  if (code) wave_child_deaf(c);
  c->error = code;
}

// ---- while it runs

/// Closes our end of a pipe. The watch must forget it first, or it would go on saying that there is something.
static void wave_child_shut(wave_child *c, int *fd) {
#ifndef __APPLE__
  if (c->watch >= 0) epoll_ctl(c->watch, EPOLL_CTL_DEL, *fd, NULL);
#endif
  close(*fd);
  *fd = -1;
}
/// Gives it as much of its input as fits. One that closed it wants no more, and that is no failure.
static void wave_child_feed(wave_child *c) {
  if (c->in < 0) return;
  string *input = &c->command.input;
  ssize_t count = write(c->in, input->data + c->fed, (size_t)(input->len - c->fed));
  if (count < 0 && (errno == EAGAIN || errno == EINTR)) return;
  if (count > 0 && (c->fed += count) < input->len) return;
  wave_child_shut(c, &c->in);
  string_drop(input), *input = string_empty;
}
/// Takes what an output has now, once.
static void wave_child_take(wave_child *c, int which) {
  // One for each thread that has a driver.
  static WAVE_OWN uint8_t piece[READS];
  if (c->out[which] < 0) return;
  size_t most = c->ended && c->left[which] < READS ? (size_t)c->left[which] : READS;
  ssize_t count = most ? read(c->out[which], piece, most) : 0;
  if (count < 0 && (errno == EAGAIN || errno == EINTR)) return;
  if (count <= 0) return wave_child_shut(c, &c->out[which]);
  c->left[which] -= count;
  memcpy(wave_string_room(&c->got[which], count), piece, (size_t)count);
  c->got[which].data[c->got[which].len += count] = 0;
}
/// Whether the child has ended since the last look. A kqueue in another one also says for ever that something is there
/// unless it is asked what: without this the driver would not wait.
static bool wave_child_look(wave_child *c) {
  bool ended = false;
#ifdef __APPLE__
  struct kevent e[4];
  int count = kevent(c->watch, NULL, 0, e, 4, &(struct timespec){0});
  for (int i = 0; i < count; i++) ended |= e[i].filter == EVFILT_PROC;
#else
  struct epoll_event e[4];
  int count = epoll_wait(c->watch, e, 4, 0);
  for (int i = 0; i < count; i++) ended |= e[i].data.fd == c->process;
#endif
  if (ended) wave_child_collect(c);
  return ended;
}

/// Tries all that can be done now, and says whether that is the end of the operation.
static bool wave_child_settles(wave_net *n, wave_child *c) {
  wave_child_feed(c);
  if (n->w.kind == IN_PIECE) {
    // Nothing is taken before somebody wants it, so a child that says much has to wait.
    for (int i = 0; i < 2 && wave_child_says(c) < 0; i++) wave_child_take(c, i ? c->last : !c->last);
    int which = wave_child_says(c);
    if (which >= 0) return wave_child_piece(n, c, which, c->got[which].len), true;
    return c->ended && c->out[0] < 0 && c->out[1] < 0;
  }
  wave_child_take(c, 0), wave_child_take(c, 1);
  if (n->w.kind == IN_RUN && !c->killed) {
    if (c->got[0].len + c->got[1].len <= c->command.most) return c->ended && c->out[0] < 0 && c->out[1] < 0;
    n->error = WAVE_NET(PROC_TOO_MUCH);
    wave_child_kill(c);
  }
  for (int i = 0; i < 2; i++) string_drop(&c->got[i]), c->got[i] = string_empty;
  return c->ended;
}
static void wave_child_over(wave_net *n, wave_child *c) {
  bool off = c->off;
  if (off) wave_child_free(c);
  n->w.who->x->io.out--;
  wave_over(&n->w, off ? CALLED_OFF : HAPPENED);
}
static void wave_child_goes_on(wave_net *n, wave_child *c) {
  // One round for each time that the driver says so: a child that never stops talking may not keep the other tasks waiting.
  do if (wave_child_settles(n, c)) return wave_child_over(n, c); while (c->ended || wave_child_look(c));
  n->op.fd = c->watch;
  wave_net_ask(n, RATEV_READABLE);
}
static void wave_child_next(wave_net *n, int result) {
  // Only a `read` is called back, and it has taken nothing by then.
  if (result == -RATEV_ECANCELED) return wave_net_over(n, result);
  if (UNLIKELY(result < 0)) wave_trap(n->w.at, "the driver cannot wait for a child: %d", -result);
  wave_child_goes_on(n, n->child);
}
static void wave_child_started(wave_tasks *x, wave_call *call) {
  (void)x;
  wave_child *c = (wave_child *)call;
  wave_net *n = c->of;
  c->starts = false;
  if (c->error) n->error = c->error;
  if (c->error || n->w.kind == IN_START) return wave_child_over(n, c);
  if (c->off) wave_child_kill(c);
  wave_child_goes_on(n, c);
}
static void wave_child_begin(wave_net *n, wave_child *c) {
  n->w.who->x->io.out++;
  if (n->w.kind != IN_START && n->w.kind != IN_RUN) return wave_child_goes_on(n, c);
  // What this program said before comes first where both write to one place.
  wave_flush();
  c->of = n, c->starts = true;
  wave_call_begin(n->w.who->x, &wave_helpers, &c->call, wave_child_spawn, c, wave_child_started, n->w.at);
}
/// The task was cancelled. What would lose the child ends it first.
static void wave_child_leave(wave_net *n, wave_child *c) {
  if (n->w.kind == IN_PIECE) return wave_net_leave(&n->w);
  if (!c->starts) { c->off = true; return wave_child_kill(c); }
  // Once a thread starts it, a `start` happens, and a `run` ends what was started.
  if (!wave_call_end(&c->call)) { c->off = n->w.kind == IN_RUN; return; }
  c->off = true;
  wave_child_over(n, c);
}
#else
static void wave_children_end(void) {}
static void wave_child_begin(wave_net *n, wave_child *c) { (void)n, (void)c; }
static void wave_child_leave(wave_net *n, wave_child *c) { (void)n, (void)c; }
#endif

// ---- children on simulated time

#ifdef WAVE_TESTS
static void wave_forget_wishes(void);
/// What the test has made up, the last one first. Its process ends with it.
static struct wave_role { struct wave_role *next; wave_command command; int64_t takes; wave_ending ending; string out[2]; } *wave_roles;
static void wave_pretend(wave_command *command, int64_t takes, wave_ending ending, str out, str error) {
  struct wave_role *r = wave_alloc(1, sizeof *r);
  *r = (struct wave_role){wave_roles, *command, takes, ending, {string_copy(out), string_copy(error)}};
  wave_roles = r;
}
static void wave_forget_roles(void) {
  for (struct wave_role *r = wave_roles, *next; r; r = next) {
    next = r->next;
    wave_command_drop(&r->command), string_drop(&r->out[0]), string_drop(&r->out[1]);
    wave_free(r, 1, sizeof *r);
  }
  wave_forget_wishes();
}
static bool wave_command_eq(const wave_command *a, const wave_command *b) {
  return str_eq(str_of(a->words), str_of(b->words)) && str_eq(str_of(a->input), str_of(b->input)) && a->args == b->args && a->vars == b->vars && a->most == b->most &&
         a->in_folder == b->in_folder && a->clean == b->clean && a->streams[0] == b->streams[0] && a->streams[1] == b->streams[1];
}
/// Why it does not start, or 0.
static int wave_child_plays(wave_child *c, const wave_tasks *x, wave_at at) {
  (void)at;
  const struct wave_role *r = wave_roles;
  while (r && !wave_command_eq(&r->command, &c->command)) r = r->next;
  if (!r) return WAVE_NET(PROC_NOT_FOUND);
  // What does not go through a pipe is never seen.
  for (int i = 0; i < 2; i++) if (c->command.streams[i] == STREAM_PIPE) c->got[i] = string_copy(str_of(r->out[i]));
  c->due = wave_later(x, r->takes), c->ending = r->ending;
  return 0;
}
#else
static void wave_forget_roles(void) {}
static int wave_child_plays(wave_child *c, const wave_tasks *x, wave_at at) {
  (void)c, (void)x;
  wave_trap(at, "a run with a seed starts no programs, as nothing could make them do the same again");
}
#endif

/// One operation where time is simulated. It waits for the end of the child alone, since what that says is there at once.
static step wave_child_play(wave_tasks *x, wave_net *n, wave_child *c) {
  wave_wait *w = &n->w;
  if (w->kind == IN_START || w->kind == IN_RUN) n->error = c->command.bad ? WAVE_NET(PROC_BAD_TEXT) : wave_child_plays(c, x, w->at);
  if (w->kind == IN_RUN && !n->error && c->got[0].len + c->got[1].len > c->command.most) n->error = WAVE_NET(PROC_TOO_MUCH);
  if (n->error || w->kind == IN_START || w->kind == IN_STOP) return wave_at_once(w, HAPPENED);
  int which = w->kind == IN_PIECE ? wave_child_says(c) : -1;
  if (which >= 0) return wave_child_piece(n, c, which, wave_some_of(x, c->got[which].len)), wave_at_once(w, HAPPENED);
  if (c->due <= wave_now(x)) return wave_at_once(w, HAPPENED);
  wave_timer_set(x, &w->timer, SLEEP, c->due);
  return wave_pause(w);
}

#ifdef WAVE_STAYS
/// The isolate that had it is over.
static void wave_child_end(task *t, wave_child *c) {
#ifdef WAVE_IO
  if (t->x->clock == REAL && !c->ended) wave_child_kill(c), wave_child_collect(c);
#endif
  (void)t;
  wave_child_free(c);
}
#endif

// ---- being asked to end
//
// The handler of a signal notes which it was and writes a byte into a pipe, since hardly anything else is allowed there. One
// operation of the driver, which is no task's own, waits for that byte, and `wave_wishes_settle` then looks at the note.
// TERM and INT are ours only while somebody waits. HUP is from the first `asked` on, so that none that comes between two of
// them ends the program.

/// The variants of `wish` in `std.wave`, in order.
enum { WISH_STOP, WISH_KEY, WISH_HUNG_UP, WISHES };
/// Tasks of the first thread, as SPEC.md has it. The others of an `await par for` look as well, and for them nobody waits.
static _Thread_local wave_queue wave_wishers;

/// All who wait get the same. `fd` says which it is.
static void wave_wish_give(int wish) {
  for (wave_wait *w; (w = wave_wishers.first);) {
#ifndef WAVE_TESTS
    w->who->x->io.out--;
#endif
    ((wave_net *)w)->fd = wish;
    wave_serve(&wave_wishers, HAPPENED);
  }
}

#ifdef WAVE_TESTS
/// What a test has made up. A timer stands for each signal.
static struct wave_wish_made { struct wave_wish_made *next; wave_timer timer; int wish; wave_at at; } *wave_wishes_made;
static bool wave_wish_asked, wave_wish_kept;
static void wave_pretend_asked(task *t, int64_t after, int wish, wave_at at) {
  struct wave_wish_made *m = wave_alloc(1, sizeof *m);
  *m = (struct wave_wish_made){.next = wave_wishes_made, .wish = wish, .at = at};
  wave_wishes_made = m;
  wave_timer_set(t->x, &m->timer, WISH, wave_later(t->x, after));
}
static void wave_wish_due(wave_timer *t) {
  const struct wave_wish_made *m = (struct wave_wish_made *)((char *)t - offsetof(struct wave_wish_made, timer));
  if (wave_wishers.first) return wave_wish_give(m->wish);
  if (m->wish != WISH_HUNG_UP || !wave_wish_asked) wave_trap(m->at, "the program is asked to end while no task waits for that, which ends it at once");
  wave_wish_kept = true;
}
static void wave_forget_wishes(void) {
  for (struct wave_wish_made *m = wave_wishes_made, *next; m; m = next) next = m->next, wave_free(m, 1, sizeof *m);
}
static void wave_wish_begin(void) {
  wave_wish_asked = true;
  if (wave_wish_kept) wave_wish_kept = false, wave_wish_give(WISH_HUNG_UP);
}
static void wave_wish_end(wave_tasks *x) { (void)x; }
#else
static void wave_wish_due(wave_timer *t) { (void)t; }
static struct { int which; bool ours; struct sigaction before; } wave_wish_signals[] = {
  [WISH_STOP] = {.which = SIGTERM}, [WISH_KEY] = {.which = SIGINT}, [WISH_HUNG_UP] = {.which = SIGHUP},
};
/// The first of TERM and INT that came, or zero, and whether a HUP did.
static atomic_int wave_asked_by;
static atomic_bool wave_hung_up;
static struct { enum { NO_PIPE, NOBODY_READS, DRIVER_READS } state; int ends[2]; wave_net net; } wave_ear;

static void wave_wish_comes(int which) {
  int error = errno;
  if (which == SIGHUP) atomic_store(&wave_hung_up, true); else atomic_compare_exchange_strong(&wave_asked_by, &(int){0}, which);
  // Where the pipe is full, somebody wakes up anyway.
  (void)!write(wave_ear.ends[1], "", 1);
  errno = error;
}
/// Whoever started this program may have had it pass over a signal, as `nohup` does. That stays so.
static void wave_wish_hear(void) {
  struct sigaction ours = {.sa_handler = wave_wish_comes, .sa_flags = SA_RESTART};
  sigfillset(&ours.sa_mask);
  for (int i = 0; i < WISHES; i++) {
    if (wave_wish_signals[i].ours) continue;
    struct sigaction *before = &wave_wish_signals[i].before;
    sigaction(wave_wish_signals[i].which, NULL, before);
    if (!(before->sa_flags & SA_SIGINFO) && before->sa_handler == SIG_IGN) continue;
    sigaction(wave_wish_signals[i].which, &ours, NULL);
    wave_wish_signals[i].ours = true;
  }
}
/// The first `count` signals do again what they did before.
static void wave_wish_let_be(int count) {
  for (int i = 0; i < count; i++) {
    if (wave_wish_signals[i].ours) sigaction(wave_wish_signals[i].which, &wave_wish_signals[i].before, NULL);
    wave_wish_signals[i].ours = false;
  }
}
/// Hands out what came, if somebody waits. Otherwise a HUP stays noted, and of the others none can come.
static void wave_wishes_settle(void) {
  if (!wave_wishers.first) return;
  if (atomic_load(&wave_asked_by)) {
    // The next one ends the program, also while what it asked for is on its way.
    wave_wish_let_be(WISH_HUNG_UP);
    return wave_wish_give(atomic_exchange(&wave_asked_by, 0) == SIGTERM ? WISH_STOP : WISH_KEY);
  }
  if (atomic_exchange(&wave_hung_up, false)) {
    wave_wish_let_be(WISH_HUNG_UP);
    return wave_wish_give(WISH_HUNG_UP);
  }
  wave_tasks *x = wave_wishers.first->who->x;
  if (x->clock == VIRTUAL || wave_ear.state == DRIVER_READS) return;
  wave_ear.state = DRIVER_READS;
  wave_ear.net = (wave_net){.w = {.kind = IN_ASKED, .state = WAITING, .who = &x->main}, .fd = -1, .op = {.fd = wave_ear.ends[0]}};
  wave_net_ask(&wave_ear.net, RATEV_READABLE);
}
static void wave_wish_heard(int result) {
  if (UNLIKELY(result < 0)) wave_trap(0, "the driver cannot wait for a signal: %d", -result);
  uint8_t all[64];
  while (read(wave_ear.ends[0], all, sizeof all) > 0) {}
  wave_ear.state = NOBODY_READS;
}
static void wave_wish_begin(void) {
  const wave_wait *w = wave_wishers.first;
  if (wave_ear.state == NO_PIPE) {
    if (pipe(wave_ear.ends)) wave_trap(w->at, "the system has no room for the pipe that a signal needs: %s", strerror(errno));
    for (int i = 0; i < 2; i++) fcntl(wave_ear.ends[i], F_SETFL, O_NONBLOCK), fcntl(wave_ear.ends[i], F_SETFD, FD_CLOEXEC);
    wave_ear.state = NOBODY_READS;
  }
  w->who->x->io.out++;
  wave_wish_hear();
  wave_wishes_settle();
}
static void wave_wish_end(wave_tasks *x) {
  x->io.out--;
  if (wave_wishers.first) return;
  wave_wish_let_be(WISH_HUNG_UP);
  // One that came just now does what it would have done. Nobody else would hear of it.
  int by = atomic_exchange(&wave_asked_by, 0);
  if (by) kill(getpid(), by);
}
/// The driver is closed already.
static void wave_wishes_close(void) {
  if (wave_ear.state == NO_PIPE) return;
  wave_wish_let_be(WISHES);
  close(wave_ear.ends[0]), close(wave_ear.ends[1]);
  wave_ear.state = NO_PIPE;
}
#endif

static step wave_wish_wait(task *t, wave_net *n, wave_at at) {
  *n = (wave_net){.fd = -1, .read = string_empty};
  if (!wave_begins(t, &n->w, IN_ASKED, at)) return GONE;
  wave_pause(&n->w);
  wave_enqueue(&wave_wishers, &n->w);
  wave_wish_begin();
  return PAUSED;
}
/// The task was cancelled.
static void wave_wish_leaves(wave_net *n) {
  wave_dequeue(&n->w);
  wave_wish_end(n->w.who->x);
  wave_over(&n->w, CALLED_OFF);
}

// ---- every operation

/// `fd` of `n` says afterwards which output a `read` gave, or is -1 once the child has ended. The caller frees `c`, unless
/// this was a `read` or a `start` that went well, or was cut off.
static step wave_child_start(task *t, wave_net *n, wave_wait_kind kind, wave_child *c, wave_at at) {
  *n = (wave_net){.fd = -1, .child = c, .read = string_empty};
  bool begins = wave_begins(t, &n->w, kind, at) || kind == IN_STOP, runs = kind == IN_END || kind == IN_STOP;
  if (!begins && kind == IN_PIECE) return GONE;
  if (!begins && (!runs || t->x->clock == VIRTUAL)) return wave_child_free(c), GONE;
  if (t->x->clock == VIRTUAL) return wave_child_play(t->x, n, c);
  if (kind == IN_START || kind == IN_RUN) {
    if (c->command.bad) return n->error = WAVE_NET(PROC_BAD_TEXT), wave_at_once(&n->w, HAPPENED);
  }
#ifdef WAVE_IO
  // A `wait` that is cut off before it began ends the child all the same.
  c->off = !begins;
  if (runs && (c->off || kind == IN_STOP)) wave_child_kill(c);
#endif
  wave_pause(&n->w);
  wave_child_begin(n, c);
  return PAUSED;
}
static void wave_child_call_back(wave_net *n) {
  wave_tasks *x = n->w.who->x;
  if (x->clock != VIRTUAL) return wave_child_leave(n, n->child);
  wave_timer_unset(x, &n->w.timer);
  if (n->w.kind != IN_PIECE) wave_child_free(n->child);
  wave_over(&n->w, CALLED_OFF);
}
/// Sets a `finished` in `R`.
#define WAVE_FINISHED(R, C) \
  (R).f_ending.tag = (C)->ending.how, (R).f_ending.as.v0._0 = (C)->ending.with; \
  for (int i = 0; i < 2; i++) { \
    string got = (C)->got[i]; \
    (C)->got[i] = string_empty, got = wave_taken_in(t, got); \
    __typeof__(&(R).f_out) to = i ? &(R).f_error : &(R).f_out; \
    to->data = got.data, to->len = got.len, to->cap = got.cap; \
  }
