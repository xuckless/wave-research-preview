#!/bin/sh
# Fetches libratev at the commit these results are from into $1, builds the prototypes there and runs them.
#   experiments/async/run.sh /tmp/wave-async [echo | bugs | agree | cost | cheap]
set -e
at=b36fa283b685434e8bd031f28dda1a233e72255d # ABI 3.2, 2026-12
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$1" && cd "$1"
[ -d libratev ] || { git clone -q https://github.com/xuckless/libratev && git -C libratev checkout -q $at; }
[ "$(git -C libratev rev-parse HEAD)" = $at ] || { echo "libratev is not at $at" >&2; exit 1; }

case $(uname) in Linux) os="uring.c epoll.c" ;; *) os=kqueue.c ;; esac
build() { # program, output, flags
  name=$1 out=$2; shift 2
  (cd libratev && clang -std=gnu11 -Wall -Wextra -Wno-implicit-fallthrough -Wno-unused-function -g "$@" -I. "$here/$name.c" $os common.c socket.c posix.c version.c -pthread -o "../$out")
}

for what in ${2:-echo bugs agree cost}; do
  case $what in
  cost) build cost cost-fast -O3 && ./cost-fast ;;
  cheap) # the rows with a kernel again, where libratev asks kqueue in the cheap way; macOS only
    (cd libratev && clang -std=gnu11 -O3 -c -Dkevent=cheap_kevent kqueue.c -o ../cheap.o && clang -std=gnu11 -w -O3 -c -I. "$here/cost.c" -o ../cost.o &&
      clang -std=gnu11 -O3 -w ../cost.o ../cheap.o "$here/cheap.c" common.c socket.c posix.c version.c -o ../cost-cheap)
    ./cost-cheap io ;;
  bugs) for bug in 1 2 3; do
       build echo echo-bug$bug -O1 -fno-sanitize-recover=all -fsanitize=address,undefined -DPLANT=$bug
       echo "== echo, planted bug $bug"
       ./echo-bug$bug 3 2>&1 | grep -m1 -E 'ERROR|: CHECK|\.[ch]:[0-9]+: |nothing left' || echo "not found"
     done
     build agree agree-bug4 -O1 -DPLANT=4
     echo "== agree, planted bug 4"
     ./agree-bug4 | head -1 ;;
  *) for how in address,undefined thread; do
       build $what $what-${how%%,*} -O1 -fno-sanitize-recover=all -fsanitize=$how
       echo "== $what, $how"
       ./$what-${how%%,*} ${3:-20}
     done ;;
  esac
done
