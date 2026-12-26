#include "beside.h"
#include <dlfcn.h>
#include <stdlib.h>
#include <string.h>

/* What it is called in OpenSSL. All of them are also in our own library, under a name with a prefix. */
#define CALLS(X)                                                    \
    X(void *, TLS_method, (void))                                   \
    X(void *, SSL_CTX_new, (const void *))                          \
    X(void, SSL_CTX_free, (void *))                                 \
    X(long, SSL_CTX_ctrl, (void *, int, long, void *))              \
    X(int, SSL_CTX_use_certificate_chain_file, (void *, const char *)) \
    X(int, SSL_CTX_use_PrivateKey_file, (void *, const char *, int)) \
    X(void *, SSL_new, (void *))                                    \
    X(void, SSL_free, (void *))                                     \
    X(void, SSL_set_connect_state, (void *))                        \
    X(void, SSL_set_accept_state, (void *))                         \
    X(void, SSL_set_bio, (void *, void *, void *))                  \
    X(int, SSL_do_handshake, (void *))                              \
    X(int, SSL_read, (void *, void *, int))                         \
    X(int, SSL_write, (void *, const void *, int))                  \
    X(int, SSL_get_error, (const void *, int))                      \
    X(void *, BIO_s_mem, (void))                                    \
    X(void *, BIO_new, (const void *))                              \
    X(int, BIO_read, (void *, void *, int))                         \
    X(int, BIO_write, (void *, const void *, int))

enum { PEM = 1, WANT_READ = 2, SET_MIN = 123, SET_MAX = 124 };

struct beside {
    void *library, *shared, *with, *in, *out;
    int is_server, is_done;
    enum { SHAKES, TALKS } stage;
#define FIELD(R, NAME, ARGS) R(*NAME) ARGS;
    CALLS(FIELD)
};

void beside_close(struct beside *b) {
    if (b->with) b->SSL_free(b->with);
    if (b->shared) b->SSL_CTX_free(b->shared);
    free(b);
}

struct beside *beside_open(const char *library, const char *chain, const char *key, int version) {
    struct beside *b = calloc(1, sizeof *b);
    if (!b) return NULL;
    b->is_server = *chain != 0;
    /* For all to see, so that the two would meet if they had a name in common. */
    b->library = dlopen(library, RTLD_NOW | RTLD_GLOBAL);
    if (!b->library) return free(b), NULL;
#define FIND(R, NAME, ARGS) if (!(b->NAME = (R(*) ARGS)dlsym(b->library, #NAME))) return free(b), NULL;
    CALLS(FIND)
    b->shared = b->SSL_CTX_new(b->TLS_method());
    int good = b->shared && b->SSL_CTX_ctrl(b->shared, SET_MIN, version, NULL) == 1 && b->SSL_CTX_ctrl(b->shared, SET_MAX, version, NULL) == 1
        && (!b->is_server || (b->SSL_CTX_use_certificate_chain_file(b->shared, chain) == 1 && b->SSL_CTX_use_PrivateKey_file(b->shared, key, PEM) == 1))
        && (b->with = b->SSL_new(b->shared)) && (b->in = b->BIO_new(b->BIO_s_mem())) && (b->out = b->BIO_new(b->BIO_s_mem()));
    if (!good) return beside_close(b), NULL;
    b->SSL_set_bio(b->with, b->in, b->out);
    if (b->is_server) b->SSL_set_accept_state(b->with); else b->SSL_set_connect_state(b->with);
    return b;
}

void beside_give(struct beside *b, const uint8_t *from, size_t len) { b->BIO_write(b->in, from, (int)len); }

int64_t beside_next(struct beside *b, uint8_t *to, size_t room) {
    if (b->stage == SHAKES) {
        int how = b->SSL_do_handshake(b->with);
        if (how != 1 && b->SSL_get_error(b->with, how) != WANT_READ) return -1;
        if (how == 1) {
            b->stage = TALKS;
            if (!b->is_server && b->SSL_write(b->with, "hello", 5) != 5) return -1;
        }
    }
    if (b->stage == TALKS) {
        char text[64];
        int got = b->SSL_read(b->with, text, sizeof text);
        if (got <= 0 && b->SSL_get_error(b->with, got) != WANT_READ) return -1;
        if (got > 0 && b->is_server && b->SSL_write(b->with, text, got) != got) return -1;
        if (got == 5 && !memcmp(text, "hello", 5)) b->is_done = 1;
    }
    int n = b->BIO_read(b->out, to, (int)room);
    return n > 0 ? n : 0;
}

int beside_is_done(struct beside *b) { return b->is_done; }
