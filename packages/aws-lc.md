# AWS-LC as a package: what was found before building it

Tried on 26 December 2026 with v5.19.0 (21 December 2026, commit 99ba0591) on a Mac with arm64. For Linux only the assembly was
tried. Not decided yet: its TLS half, `libssl`, is C++, and `SPEC.md` leaves C++ for later.

- **To compile it** takes no CMake, Go or Perl: 252 C files and 125 `.S` for `libcrypto`. `sources` has to take `.S`, and no way to
  choose is needed: the files in `generated-src` guard themselves by system and chip, and around each of the other 207 goes a file of
  three lines (`#if`, `#include`, `#endif`) that `fetch.py` can write. `bignum_emontredc_8n.S` fails for macOS on x86-64 with the
  Clang of Apple 21.0.0, and nobody knows yet why.
- **Defines:** `BORINGSSL_IMPLEMENTATION`, `S2N_BN_HIDE_SYMBOLS`, `NDEBUG`, `DISABLE_CPU_JITTER_ENTROPY`, and
  `BORINGSSL_NO_STATIC_INITIALIZER`, after which we call `CRYPTO_library_init`. `rand.c` has a function that wipes keys when the
  program ends, which `wave build` refuses. A file that defines `destructor` away and includes `bcm.c` takes it out, and then nothing
  wipes them unless we do.
- **Size:** 957 files with 30.8 MB for macOS and Linux on both chips, both halves and all headers. The limits of a package are enough.
- **Names:** `BORINGSSL_PREFIX` works without Go. Two headers of `#define`s, for 4,434 names, are made of what `nm` shows, anew for each
  release. One program had this and OpenSSL 3.6.5 in it. About 20 C++ names stay without the prefix.
- **`abandon`:** not by our allocator. The random state of each thread comes from the same `OPENSSL_malloc` as everything else and
  outlives the isolate. So the runtime keeps a list of the objects of C, each with the function that frees it, and calls those when the
  isolate ends. The package promises that no lock is held between two calls, and that each object may be freed then.
- **Threads:** `threads = true` fits. `ssl.h` says that an `SSL_CTX` may be shared once nobody changes it, and that an `SSL` is for one
  thread at a time. Errors are kept for each thread, so our C reads them in the same call.
- **Trusted roots:** `SSL_CERT_FILE`, then the file of the system: `/etc/ssl/cert.pem` on macOS, and on Linux the places of the
  distributions. That file does not know what somebody added to the keychain of macOS.
- **Holes:** GitHub lists six advisories, all of 2026. The last, of 23 November, came twelve weeks after the release that mends it
  (v5.7.0, 31 August). So a daily job has to look at releases and not only at advisories: it makes a branch with `fetch.py` and new
  prefix headers and runs the tests on both systems, a person reads and releases that, and the old version goes under `unsafe`.
