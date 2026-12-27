/* What stands between Wave and s2n-tls. It does no input or output: bytes come in and go out through what each call is given,
   and nothing of that is kept once the call is over. */
#pragma once

#include <stddef.h>
#include <stdint.h>

/* What a call ends with. `tls.wave` has the same numbers. */
enum {
    WAVE_TLS_DONE,
    WAVE_TLS_WANTS_BYTES,
    WAVE_TLS_WANTS_ROOM,
    WAVE_TLS_CUT_SHORT,
    WAVE_TLS_BROKEN,
    WAVE_TLS_TOLD,
    WAVE_TLS_NOTHING_SHARED,
    WAVE_TLS_WRONG_NAME,
    WAVE_TLS_UNKNOWN_ROOT,
    WAVE_TLS_EXPIRED,
    WAVE_TLS_NOT_YET_VALID,
    WAVE_TLS_BAD_CERTIFICATE,
    WAVE_TLS_NO_MEMORY,
    WAVE_TLS_OURS,
    WAVE_TLS_BAD_CHAIN,
    WAVE_TLS_BAD_KEY,
    WAVE_TLS_NO_MATCH,
};

/* What all sessions of one kind share. It lives until it is let go of and the last session that uses it is closed. */
struct wave_tls_setup;
struct wave_tls_setup *wave_tls_new_setup(void);
void wave_tls_let_go(struct wave_tls_setup *setup);
/* One certificate in PEM. Gives 0 if it is a root now. */
int wave_tls_trust(struct wave_tls_setup *setup, const char *pem);
int wave_tls_identify(struct wave_tls_setup *setup, const uint8_t *chain, size_t chain_len, const uint8_t *key, size_t key_len);
int wave_tls_speaks(struct wave_tls_setup *setup, const uint8_t *protocol, size_t len);

struct wave_tls_session;
/* A client says whom it wants to reach, and a server gives no name. */
struct wave_tls_session *wave_tls_open(struct wave_tls_setup *setup, const char *name);
void wave_tls_close(struct wave_tls_session *session);

/* `used` of the bytes that came, `made` of the bytes to send, and `got` of what they say. */
struct wave_tls_went {
    size_t used, made, got;
};
int wave_tls_shake(struct wave_tls_session *session, const uint8_t *in, size_t have, int ended, uint8_t *out, size_t room, struct wave_tls_went *went);
int wave_tls_read(struct wave_tls_session *session, const uint8_t *in, size_t have, int ended, uint8_t *out, size_t room, uint8_t *to, size_t to_room, struct wave_tls_went *went);
/* `used` counts what was taken of `from`. */
int wave_tls_write(struct wave_tls_session *session, const uint8_t *from, size_t len, uint8_t *out, size_t room, struct wave_tls_went *went);
int wave_tls_end(struct wave_tls_session *session, uint8_t *out, size_t room, struct wave_tls_went *went);

/* The number of the alert after WAVE_TLS_TOLD, the protocol that both chose or nothing, and the nanoseconds that a session which
   failed has to stay open. */
int wave_tls_alert(struct wave_tls_session *session);
/* For bytes that were refused without s2n-tls seeing them: `end` then says `unexpected_message`. */
void wave_tls_unexpected(struct wave_tls_session *session);
const char *wave_tls_protocol(struct wave_tls_session *session);
uint64_t wave_tls_pause(struct wave_tls_session *session);
