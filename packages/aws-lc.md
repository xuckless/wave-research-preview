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
- **The C stays outside of isolates.** Whoever has the connection also has the TLS of it, and the work inside gets and gives plain bytes. So
  no object of C lies where a trap can happen, and `abandon` and a list of what is to be freed then are not needed. After a trap the
  session is whole and can still be ended in order. What TLS does with the bytes of strangers runs in C, which an isolate would not
  hold anyway.
- **What it wraps:** bytes in and bytes out, no socket, no file and no thread. Nothing public has a name, a type or an error of the C.
  Chain, name and dates are always checked, and there is no switch. The versions and ciphers are the policy of s2n-tls called
  `20251014`, by its day and not as `default`, so that a new release changes nothing unseen.
- **The pause after a failure:** s2n-tls would sleep for 10 to 30 seconds, and with it all tasks of the thread. The time from a broken record
  to the end of the connection could else tell something of the keys, as in Lucky 13. Its guide lets the caller do it, who then has to
  keep the connection open and silent for so long. So `pause` says how long, `clock.sleep` waits, and `end` says nothing before that.
- **Memory:** s2n-tls locks what it has in RAM, of which a system allows little for each user. Ours is not locked, so a key can get into the
  swap file. What is freed is wiped first.
- **The environment:** `S2N_INTEG_TEST` would allow what only its tests may do. It is switched off again, whatever the variable says.
- **Threads:** `threads = true` fits. s2n-tls lets connections share a config that nobody changes any more, and a connection is for one
  thread at a time. Errors are kept for each thread, so our C reads them in the same call.
- **Trusted roots:** `SSL_CERT_FILE`, then the file of the system: `/etc/ssl/cert.pem` on macOS, and on Linux the places of the
  distributions. That file does not know what somebody added to the keychain of macOS.
- **Holes:** GitHub lists six advisories, all of 2026. The last, of 23 November, came twelve weeks after the release that mends it
  (v5.7.0, 31 August). So a daily job has to look at releases and not only at advisories: it makes a branch with `fetch.py` and new
  prefix headers and runs the tests on both systems, a person reads and releases that, and the old version goes under `unsafe`.
