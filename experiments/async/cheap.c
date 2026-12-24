// kevent with a timeout of zero and nothing to give takes 13 µs on the macOS this was written on, and 0.2 µs when it is
// asked with KEVENT_FLAG_IMMEDIATE. libratev asks in the first way. Its kqueue.c is built with -Dkevent=cheap_kevent, so
// that it calls this, to see what the second way would change.
#include <sys/event.h>
#include <sys/types.h>
#include <stdbool.h>
#include <time.h>

int cheap_kevent(int q, const struct kevent *changes, int nchanges, struct kevent *events, int nevents, const struct timespec *t) {
  // A kqueue takes events of one kind only, so all calls go this way. libratev hands over 64 at most.
  struct kevent64_s in[64], out[64];
  bool now = t && !t->tv_sec && !t->tv_nsec;
  for (int i = 0; i < nchanges; i++) in[i] = (struct kevent64_s){changes[i].ident, changes[i].filter, changes[i].flags, changes[i].fflags, changes[i].data, (uint64_t)changes[i].udata, {0, 0}};
  int n = kevent64(q, in, nchanges, out, nevents, now ? KEVENT_FLAG_IMMEDIATE : 0, now ? 0 : t);
  for (int i = 0; i < n; i++) events[i] = (struct kevent){out[i].ident, out[i].filter, out[i].flags, out[i].fflags, out[i].data, (void *)out[i].udata};
  return n;
}
