#include "between.h"
#include "with-s2n.h"
#include "api/s2n.h"
#include <openssl/crypto.h>
#include <pthread.h>

static int failed;

static void ready(void) {
    CRYPTO_library_init();
    failed = s2n_disable_atexit() != S2N_SUCCESS || s2n_init() != S2N_SUCCESS;
}

int wave_tls_ready(void) {
    static pthread_once_t once = PTHREAD_ONCE_INIT;
    return pthread_once(&once, ready) != 0 || failed;
}
