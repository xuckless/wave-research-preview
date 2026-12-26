/* What AWS-LC is compiled with, in front of each of its files. */
#pragma once
#define BORINGSSL_IMPLEMENTATION
#define S2N_BN_HIDE_SYMBOLS
#ifndef NDEBUG
#define NDEBUG
#endif
/* Randomness comes from the system, and none is measured from how the processor runs. */
#define DISABLE_CPU_JITTER_ENTROPY
/* Nothing runs before `main`: whoever uses it calls `CRYPTO_library_init`. */
#define BORINGSSL_NO_STATIC_INITIALIZER
