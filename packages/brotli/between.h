/* What stands between Wave and Brotli where Wave has no words for the C: places that point to pointers, and functions that may
   be null. */
#pragma once
#include <brotli/decode.h>
#include <brotli/encode.h>

/* How much of what was given was used, and how much came out. */
typedef struct {
    size_t used;
    size_t made;
} wave_brotli_went;

/* Null if there is no memory. */
BrotliDecoderState *wave_brotli_unpacker(void);
BrotliEncoderState *wave_brotli_packer(int quality);

/* Gives a BrotliDecoderResult, or in place of BROTLI_DECODER_RESULT_ERROR the code of the error, which is below zero. */
int wave_brotli_unpack(BrotliDecoderState *state, const uint8_t *from, size_t have, uint8_t *to, size_t room, wave_brotli_went *went);
/* With `last` nothing more may be given after `from`. Gives 0 if there is no memory, 2 if all has come out, and else 1. */
int wave_brotli_pack(BrotliEncoderState *state, int last, const uint8_t *from, size_t have, uint8_t *to, size_t room, wave_brotli_went *went);
const char *wave_brotli_said(int code);
