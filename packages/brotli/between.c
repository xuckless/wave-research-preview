#include "between.h"

BrotliDecoderState *wave_brotli_unpacker(void) {
    return BrotliDecoderCreateInstance(NULL, NULL, NULL);
}

BrotliEncoderState *wave_brotli_packer(int quality) {
    BrotliEncoderState *state = BrotliEncoderCreateInstance(NULL, NULL, NULL);
    if (state != NULL && !BrotliEncoderSetParameter(state, BROTLI_PARAM_QUALITY, (uint32_t)quality)) {
        BrotliEncoderDestroyInstance(state);
        return NULL;
    }
    return state;
}

int wave_brotli_unpack(BrotliDecoderState *state, const uint8_t *from, size_t have, uint8_t *to, size_t room, wave_brotli_went *went) {
    size_t left = have, free = room;
    BrotliDecoderResult result = BrotliDecoderDecompressStream(state, &left, &from, &free, &to, NULL);
    *went = (wave_brotli_went){ have - left, room - free };
    return result == BROTLI_DECODER_RESULT_ERROR ? (int)BrotliDecoderGetErrorCode(state) : (int)result;
}

int wave_brotli_pack(BrotliEncoderState *state, int last, const uint8_t *from, size_t have, uint8_t *to, size_t room, wave_brotli_went *went) {
    size_t left = have, free = room;
    BROTLI_BOOL fine = BrotliEncoderCompressStream(state, last ? BROTLI_OPERATION_FINISH : BROTLI_OPERATION_PROCESS, &left, &from, &free, &to, NULL);
    *went = (wave_brotli_went){ have - left, room - free };
    return !fine ? 0 : BrotliEncoderIsFinished(state) ? 2 : 1;
}

const char *wave_brotli_said(int code) {
    return BrotliDecoderErrorString((BrotliDecoderErrorCode)code);
}
