// Android Binder, CVE-2019-2215: a thread's wait queue is linked into an epoll list. The thread is freed when it exits,
// and the epoll entry still points into it; removing the entry later writes into freed memory.
#include <stdio.h>
#include <stdlib.h>

struct node { struct node *prev, *next; };
struct thread { int looper; struct node wait; };

static void unlink_node(struct node *n) { n->prev->next = n->next; n->next->prev = n->prev; }

int main(void) {
  struct node epoll = {&epoll, &epoll};
  struct thread *t = malloc(sizeof *t);
  t->wait = (struct node){&epoll, &epoll};
  epoll.next = epoll.prev = &t->wait; // epoll waits on the thread's queue
  free(t);                             // BINDER_THREAD_EXIT frees the thread
  unlink_node(epoll.next);             // epoll cleanup unlinks the entry inside freed memory
  printf("unlinked\n");
  return 0;
}
