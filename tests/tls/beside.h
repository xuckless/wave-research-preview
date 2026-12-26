/* The OpenSSL of the system in the same program, without its headers, which not every system has. */
#pragma once
#include <stddef.h>
#include <stdint.h>

struct beside;
/* A client that trusts everybody where there is no `chain`, or else a server that sends back what it gets. Nothing if `library`
   has no OpenSSL. `version` is 0x0303 or 0x0304, and it speaks no other. */
struct beside *beside_open(const char *library, const char *chain, const char *key, int version);
void beside_close(struct beside *b);
void beside_give(struct beside *b, const uint8_t *from, size_t len);
/* Goes on as far as it can. Gives how much there is to send, or -1 if it failed. */
int64_t beside_next(struct beside *b, uint8_t *to, size_t room);
/* Whether a client has got its `hello` back. */
int beside_is_done(struct beside *b);
