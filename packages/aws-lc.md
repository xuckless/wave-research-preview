# TLS: why the package is made as it is

Settled on 26 December 2026 with AWS-LC v5.19.0 (21 December 2026) and s2n-tls v1.7.17. The TLS of AWS-LC itself, `libssl`, is C++, and
`SPEC.md` leaves C++ for later. So s2n-tls, which is C, stands on the C half of AWS-LC.

- **One package for both.** s2n-tls is built with the headers of exactly the libcrypto that it is linked with, and what it switches on
  depends on that version. So the two are tested, released and withdrawn as a pair.
- **When a release of theirs comes in:** only when it mends something that we use, and not each of the fifteen a year, since every one
  stays in the history for ever. The two came with 32.6 MB, about 5 MB packed.
- **To compile it** takes no CMake, Go or Perl. `[c]` has no options for Clang, so a file in `made/` stands for each source: it sets what
  the builds of the two would set, says for which processor the file is, and includes it. `packages/tls.py` writes these files, and leaves
  out what no source includes. `bignum_emontredc_8n.S` for x86-64 is out, since only arm64 calls it and Clang on macOS does not take it.
- **Nothing before `main`:** `BORINGSSL_NO_STATIC_INITIALIZER`, after which we call `CRYPTO_library_init`. `rand.c` has a function that
  wipes keys when the program ends, which `wave build` refuses. It stays as a function that nobody calls.
- **Randomness** comes from the system. `DISABLE_CPU_JITTER_ENTROPY` leaves out the source that is slow and measures the processor.
- **Names:** `BORINGSSL_PREFIX` works without Go, so a program may have an OpenSSL as well. Two headers of `#define`s, for 4,075 names, are
  made of what `nm` shows, anew for each release and each system: `packages/tls.py` says how. The names of s2n-tls begin with `s2n_`
  and stay.
- **`abandon`:** not by our allocator. The random state of each thread comes from the same `OPENSSL_malloc` as everything else and
  outlives the isolate. So the runtime keeps a list of the objects of C, each with the function that frees it, and calls those when the
  isolate ends. The package promises that no lock is held between two calls, and that each object may be freed then.
- **Threads:** `threads = true` fits. s2n-tls lets connections share a config that nobody changes any more, and a connection is for one
  thread at a time. Errors are kept for each thread, so our C reads them in the same call.
- **Trusted roots:** `SSL_CERT_FILE`, then the file of the system: `/etc/ssl/cert.pem` on macOS, and on Linux the places of the
  distributions. That file does not know what somebody added to the keychain of macOS.
- **Holes:** GitHub lists six advisories, all of 2026. The last, of 23 November, came twelve weeks after the release that mends it
  (v5.7.0, 31 August). So a daily job has to look at releases and not only at advisories: it makes a branch with `fetch.py` and new
  prefix headers and runs the tests on both systems, a person reads and releases that, and the old version goes under `unsafe`.
