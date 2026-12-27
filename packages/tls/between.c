#include "between.h"
#include "with-s2n.h"
#include "api/s2n.h"
#include "error/s2n_errno.h"
#include "tls/s2n_alerts.h"
#include "tls/s2n_connection.h"
#include "utils/s2n_safety.h"
#include <errno.h>
#include <openssl/crypto.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* TLS 1.2 and 1.3 with forward secrecy alone. It is named by its day, so that a new version of s2n-tls changes nothing unseen. */
#define POLICY "20251014"

/* ---- Getting ready */

/* s2n-tls would lock each piece of memory in RAM, of which a system allows few. What it frees it wipes in any case. */
static int nothing(void) { return S2N_SUCCESS; }
static int get(void **at, uint32_t wanted, uint32_t *got) {
    *at = malloc(wanted);
    *got = wanted;
    return *at ? S2N_SUCCESS : S2N_FAILURE;
}
static int give_back(void *at, uint32_t size) {
    (void)size;
    free(at);
    return S2N_SUCCESS;
}

static int failed;

static void get_ready(void) {
    CRYPTO_library_init();
    failed = s2n_disable_atexit() || s2n_mem_set_callbacks(nothing, nothing, get, give_back) || s2n_init();
    /* Two variables of the environment switch on what is for its own tests. */
    failed = failed || s2n_in_integ_test_set(false) || s2n_stack_traces_enabled_set(false);
}

/* Once for the whole program, and nothing of the two libraries runs before. */
static int ready(void) {
    static pthread_once_t once = PTHREAD_ONCE_INIT;
    return pthread_once(&once, get_ready) == 0 && !failed;
}

/* ---- What went wrong */

static const struct { int error, means; } MEANINGS[] = {
    {S2N_ERR_CERT_INVALID_HOSTNAME, WAVE_TLS_WRONG_NAME},
    {S2N_ERR_CERT_UNTRUSTED, WAVE_TLS_UNKNOWN_ROOT},
    {S2N_ERR_CERT_EXPIRED, WAVE_TLS_EXPIRED},
    {S2N_ERR_CERT_NOT_YET_VALID, WAVE_TLS_NOT_YET_VALID},
    {S2N_ERR_CERT_REVOKED, WAVE_TLS_BAD_CERTIFICATE},
    {S2N_ERR_CERT_TYPE_UNSUPPORTED, WAVE_TLS_BAD_CERTIFICATE},
    {S2N_ERR_CERT_INVALID, WAVE_TLS_BAD_CERTIFICATE},
    {S2N_ERR_CERT_MAX_CHAIN_DEPTH_EXCEEDED, WAVE_TLS_BAD_CERTIFICATE},
    {S2N_ERR_CERT_UNHANDLED_CRITICAL_EXTENSION, WAVE_TLS_BAD_CERTIFICATE},
    {S2N_ERR_CERT_INTENT_INVALID, WAVE_TLS_BAD_CERTIFICATE},
    {S2N_ERR_DECODE_CERTIFICATE, WAVE_TLS_BAD_CERTIFICATE},
    {S2N_ERR_SECURITY_POLICY_INCOMPATIBLE_CERT, WAVE_TLS_BAD_CERTIFICATE},
    {S2N_ERR_CIPHER_NOT_SUPPORTED, WAVE_TLS_NOTHING_SHARED},
    {S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED, WAVE_TLS_NOTHING_SHARED},
    {S2N_ERR_NO_APPLICATION_PROTOCOL, WAVE_TLS_NOTHING_SHARED},
    {S2N_ERR_NO_VALID_SIGNATURE_SCHEME, WAVE_TLS_NOTHING_SHARED},
    {S2N_ERR_ECDHE_UNSUPPORTED_CURVE, WAVE_TLS_NOTHING_SHARED},
    {S2N_ERR_ALLOC, WAVE_TLS_NO_MEMORY},
};
static const int KINDS[] = {
    [S2N_ERR_T_OK] = WAVE_TLS_OURS,
    [S2N_ERR_T_IO] = WAVE_TLS_OURS,
    [S2N_ERR_T_CLOSED] = WAVE_TLS_CUT_SHORT,
    [S2N_ERR_T_BLOCKED] = WAVE_TLS_WANTS_BYTES,
    [S2N_ERR_T_ALERT] = WAVE_TLS_TOLD,
    [S2N_ERR_T_PROTO] = WAVE_TLS_BROKEN,
    [S2N_ERR_T_INTERNAL] = WAVE_TLS_OURS,
    [S2N_ERR_T_USAGE] = WAVE_TLS_OURS,
};

/* What fails for one of these reasons tells nothing secret, and is said to the other side by an alert of its own. Every other
 * failure is one and the same from outside: `bad_record_mac`, after a pause. So nobody who forges records learns how far one
 * got. s2n-tls itself would only say `close_notify`, and here nothing goes out before the pause is over, see tls.wave.
 *
 * The policy above has no CBC suite, only AES-GCM and ChaCha20-Poly1305, so there is no padding that could be checked
 * before a tag. s2n-tls draws its pause for a header that it refuses and for a record that does not open. It draws none for
 * what it finds once a record is open: a TLS 1.3 record of nothing but padding, one that is too long in there, or a content
 * type that nobody knows. Only who has the keys can make such a record, and it is answered like the others all the same. */
static const uint8_t SAYS[] = {
    [WAVE_TLS_NOTHING_SHARED] = S2N_TLS_ALERT_HANDSHAKE_FAILURE,
    [WAVE_TLS_WRONG_NAME] = S2N_TLS_ALERT_BAD_CERTIFICATE,
    [WAVE_TLS_UNKNOWN_ROOT] = S2N_TLS_ALERT_UNKNOWN_CA,
    [WAVE_TLS_EXPIRED] = S2N_TLS_ALERT_CERTIFICATE_EXPIRED,
    [WAVE_TLS_NOT_YET_VALID] = S2N_TLS_ALERT_BAD_CERTIFICATE,
    [WAVE_TLS_BAD_CERTIFICATE] = S2N_TLS_ALERT_BAD_CERTIFICATE,
};

static int meaning(int error) {
    for (size_t i = 0; i < sizeof MEANINGS / sizeof *MEANINGS; i++) {
        if (MEANINGS[i].error == error) return MEANINGS[i].means;
    }
    return KINDS[s2n_error_get_type(error)];
}

/* ---- What sessions share */

struct wave_tls_setup {
    struct s2n_config *config;
    struct s2n_cert_chain_and_key *own;
    atomic_int users;
};

void wave_tls_let_go(struct wave_tls_setup *setup) {
    if (atomic_fetch_sub(&setup->users, 1) > 1) return;
    if (setup->config) s2n_config_free(setup->config);
    if (setup->own) s2n_cert_chain_and_key_free(setup->own);
    free(setup);
}

/* The pause after a failure is timed here and slept by `clock.sleep`. So both read one clock: s2n-tls would take the one that
 * runs at the pace of the hardware, which over a pause of seconds falls behind the one of the sleep, and `end` then comes
 * a moment too early and says nothing. */
static int monotonic(void *unused, uint64_t *nanoseconds) {
    struct timespec now;
    if (clock_gettime(CLOCK_MONOTONIC, &now)) return -1;
    *nanoseconds = (uint64_t)now.tv_sec * 1000000000 + (uint64_t)now.tv_nsec;
    return 0;
}

struct wave_tls_setup *wave_tls_new_setup(void) {
    if (!ready()) return NULL;
    struct wave_tls_setup *setup = calloc(1, sizeof *setup);
    if (!setup) return NULL;
    atomic_init(&setup->users, 1);
    /* This one trusts nobody yet. */
    setup->config = s2n_config_new_minimal();
    if (setup->config && !s2n_config_set_cipher_preferences(setup->config, POLICY) && !s2n_config_set_recv_multi_record(setup->config, true) &&
        !s2n_config_set_monotonic_clock(setup->config, monotonic, NULL))
        return setup;
    wave_tls_let_go(setup);
    return NULL;
}

int wave_tls_trust(struct wave_tls_setup *setup, const char *pem) { return s2n_config_add_pem_to_trust_store(setup->config, pem); }

int wave_tls_identify(struct wave_tls_setup *setup, const uint8_t *chain, size_t chain_len, const uint8_t *key, size_t key_len) {
    if (chain_len > UINT32_MAX) return WAVE_TLS_BAD_CHAIN;
    if (key_len > UINT32_MAX) return WAVE_TLS_BAD_KEY;
    /* First without the key, to know which of the two is wrong. */
    struct s2n_cert_chain_and_key *alone = s2n_cert_chain_and_key_new();
    if (!alone) return WAVE_TLS_NO_MEMORY;
    int reads = !s2n_cert_chain_and_key_load_public_pem_bytes(alone, (uint8_t *)chain, (uint32_t)chain_len);
    s2n_cert_chain_and_key_free(alone);
    if (!reads) return WAVE_TLS_BAD_CHAIN;
    if (!(setup->own = s2n_cert_chain_and_key_new())) return WAVE_TLS_NO_MEMORY;
    if (s2n_cert_chain_and_key_load_pem_bytes(setup->own, (uint8_t *)chain, (uint32_t)chain_len, (uint8_t *)key, (uint32_t)key_len))
        return s2n_errno == S2N_ERR_KEY_MISMATCH ? WAVE_TLS_NO_MATCH : WAVE_TLS_BAD_KEY;
    return s2n_config_add_cert_chain_and_key_to_store(setup->config, setup->own) ? WAVE_TLS_BAD_CHAIN : WAVE_TLS_DONE;
}

int wave_tls_speaks(struct wave_tls_setup *setup, const uint8_t *protocol, size_t len) {
    return len > UINT8_MAX || s2n_config_append_protocol_preference(setup->config, protocol, (uint8_t)len);
}

/* ---- Sessions */

struct wave_tls_session {
    struct s2n_connection *with;
    struct wave_tls_setup *setup;
    /* What the call that runs was given. */
    const uint8_t *in;
    uint8_t *out;
    size_t have, room;
    int ended;
    struct wave_tls_went *went;
};

/* An alert that s2n-tls has chosen itself stays. */
static void say(struct wave_tls_session *s, uint8_t alert) {
    if (!s->with->reader_alert_out) s->with->reader_alert_out = alert;
}

/* The session is over, for `how`, which s2n_errno still says more of. */
static void fails(struct wave_tls_session *s, int how) {
    uint8_t own = (size_t)how < sizeof SAYS ? SAYS[how] : 0;
    say(s, own ? own : S2N_TLS_ALERT_BAD_RECORD_MAC);
    struct s2n_connection *with = s->with;
    /* Drawn as s2n-tls draws its own. */
    if (!own && !s2n_connection_get_delay(with)) s2n_result_ignore(s2n_connection_apply_error_blinding(&with));
}

static size_t least(size_t a, size_t b) { return a < b ? a : b; }

static int comes(void *at, uint8_t *to, uint32_t len) {
    struct wave_tls_session *s = at;
    size_t n = least(len, s->have - s->went->used);
    if (!n && !s->ended) return errno = EAGAIN, -1;
    if (n) memcpy(to, s->in + s->went->used, n);
    s->went->used += n;
    return (int)n;
}

static int goes(void *at, const uint8_t *from, uint32_t len) {
    struct wave_tls_session *s = at;
    size_t n = least(len, s->room - s->went->made);
    if (!n) return errno = EAGAIN, -1;
    memcpy(s->out + s->went->made, from, n);
    s->went->made += n;
    return (int)n;
}

struct wave_tls_session *wave_tls_open(struct wave_tls_setup *setup, const char *name) {
    struct wave_tls_session *s = calloc(1, sizeof *s);
    if (!s) return NULL;
    s->with = s2n_connection_new(name ? S2N_CLIENT : S2N_SERVER);
    if (!s->with) return free(s), NULL;
    atomic_fetch_add(&setup->users, 1);
    s->setup = setup;
    /* It would sleep, and all tasks of the thread with it. See `pause` in tls.wave. */
    if (s2n_connection_set_blinding(s->with, S2N_SELF_SERVICE_BLINDING) || s2n_connection_set_config(s->with, setup->config) || (name && s2n_set_server_name(s->with, name))
        || s2n_connection_set_recv_cb(s->with, comes) || s2n_connection_set_recv_ctx(s->with, s) || s2n_connection_set_send_cb(s->with, goes) || s2n_connection_set_send_ctx(s->with, s)
        /* Else each session that waits holds two buffers of 16 KB. */
        || s2n_connection_set_dynamic_buffers(s->with, true)) {
        wave_tls_close(s);
        return NULL;
    }
    return s;
}

void wave_tls_close(struct wave_tls_session *s) {
    s2n_connection_free(s->with);
    wave_tls_let_go(s->setup);
    free(s);
}

static void lend(struct wave_tls_session *s, const uint8_t *in, size_t have, int ended, uint8_t *out, size_t room, struct wave_tls_went *went) {
    *went = (struct wave_tls_went){0};
    s->in = in, s->have = have, s->ended = ended, s->out = out, s->room = room, s->went = went;
}

/* `result` of s2n-tls as one of ours. */
static int over(struct wave_tls_session *s, int64_t result, s2n_blocked_status blocked) {
    int how = result < 0 ? meaning(s2n_errno) : WAVE_TLS_DONE;
    if (how == WAVE_TLS_BROKEN || how >= WAVE_TLS_NOTHING_SHARED) fails(s, how);
    s->in = NULL, s->out = NULL, s->went = NULL;
    return how == WAVE_TLS_WANTS_BYTES && blocked == S2N_BLOCKED_ON_WRITE ? WAVE_TLS_WANTS_ROOM : how;
}

int wave_tls_shake(struct wave_tls_session *s, const uint8_t *in, size_t have, int ended, uint8_t *out, size_t room, struct wave_tls_went *went) {
    s2n_blocked_status blocked = S2N_NOT_BLOCKED;
    lend(s, in, have, ended, out, room, went);
    int result = s2n_negotiate(s->with, &blocked);
    int how = over(s, result, blocked);
    /* What only the handshake needs. */
    if (how == WAVE_TLS_DONE && s2n_connection_free_handshake(s->with)) return WAVE_TLS_OURS;
    return how;
}

int wave_tls_read(struct wave_tls_session *s, const uint8_t *in, size_t have, int ended, uint8_t *out, size_t room, uint8_t *to, size_t to_room, struct wave_tls_went *went) {
    s2n_blocked_status blocked = S2N_NOT_BLOCKED;
    lend(s, in, have, ended, out, room, went);
    ssize_t got = s2n_recv(s->with, to, (ssize_t)to_room, &blocked);
    if (got > 0) went->got = (size_t)got;
    return over(s, got, blocked);
}

int wave_tls_write(struct wave_tls_session *s, const uint8_t *from, size_t len, uint8_t *out, size_t room, struct wave_tls_went *went) {
    s2n_blocked_status blocked = S2N_NOT_BLOCKED;
    lend(s, NULL, 0, 0, out, room, went);
    ssize_t took = s2n_send(s->with, from, (ssize_t)len, &blocked);
    went->used = took > 0 ? (size_t)took : 0;
    return over(s, took, blocked);
}

int wave_tls_end(struct wave_tls_session *s, uint8_t *out, size_t room, struct wave_tls_went *went) {
    s2n_blocked_status blocked = S2N_NOT_BLOCKED;
    lend(s, NULL, 0, 0, out, room, went);
    return over(s, s2n_shutdown_send(s->with, &blocked), blocked);
}

void wave_tls_unexpected(struct wave_tls_session *s) { say(s, S2N_TLS_ALERT_UNEXPECTED_MESSAGE); }
int wave_tls_alert(struct wave_tls_session *s) { return s2n_connection_get_alert(s->with); }
const char *wave_tls_protocol(struct wave_tls_session *s) { return s2n_get_application_protocol(s->with); }
uint64_t wave_tls_pause(struct wave_tls_session *s) { return s2n_connection_get_delay(s->with); }
