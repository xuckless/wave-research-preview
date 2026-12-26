/* What s2n-tls is compiled with, in front of each of its files. */
#pragma once
#ifndef NDEBUG
#define NDEBUG
#endif
#ifdef __APPLE__
/* The next header asks for POSIX alone, and s2n-tls needs a little more than that. */
#define _DARWIN_C_SOURCE
#endif
#include "utils/s2n_prelude.h"

/* What its build finds out by compiling the small programs in its tests/features. Left out is TLS in the kernel
   (S2N_KTLS_SUPPORTED, S2N_LINUX_SENDFILE), since the bytes go through us, and the trace of the stack (S2N_EXECINFO_AVAILABLE). */
#define S2N_ATOMIC_SUPPORTED 1
#define S2N_CLOEXEC_SUPPORTED 1
#define S2N_CLOEXEC_XOPEN_SUPPORTED 1
#define S2N_DIAGNOSTICS_POP_SUPPORTED 1
#define S2N_DIAGNOSTICS_PUSH_SUPPORTED 1
#define S2N_FALL_THROUGH_SUPPORTED 1
#ifdef __linux__
#define S2N_CLONE_SUPPORTED 1
#define S2N_FEATURES_AVAILABLE 1
#endif
#ifdef __x86_64__
#define S2N_CPUID_AVAILABLE 1
#endif

/* The same for what this AWS-LC has. It has none of the engines and providers of OpenSSL. */
#define S2N_LIBCRYPTO_SUPPORTS_ASN1_STRING_GET0_DATA 1
#define S2N_LIBCRYPTO_SUPPORTS_CONST_X509_GETTERS 1
#define S2N_LIBCRYPTO_SUPPORTS_CUSTOM_OID 1
#define S2N_LIBCRYPTO_SUPPORTS_EC_KEY_CHECK_FIPS 1
#define S2N_LIBCRYPTO_SUPPORTS_EVP_AEAD_TLS 1
#define S2N_LIBCRYPTO_SUPPORTS_EVP_KEM 1
#define S2N_LIBCRYPTO_SUPPORTS_EVP_MD5_SHA1_HASH 1
#define S2N_LIBCRYPTO_SUPPORTS_EVP_MD_CTX_SET_PKEY_CTX 1
#define S2N_LIBCRYPTO_SUPPORTS_EVP_RC4 1
#define S2N_LIBCRYPTO_SUPPORTS_FLAG_NO_CHECK_TIME 1
#define S2N_LIBCRYPTO_SUPPORTS_GET0_CHAIN 1
#define S2N_LIBCRYPTO_SUPPORTS_HKDF 1
#define S2N_LIBCRYPTO_SUPPORTS_MLDSA 1
#define S2N_LIBCRYPTO_SUPPORTS_MLKEM 1
#define S2N_LIBCRYPTO_SUPPORTS_PRIVATE_RAND 1
#define S2N_LIBCRYPTO_SUPPORTS_PUBLIC_RAND 1
#define S2N_LIBCRYPTO_SUPPORTS_RSA_PSS_SIGNING 1
#define S2N_LIBCRYPTO_SUPPORTS_SHAKE 1
#define S2N_LIBCRYPTO_SUPPORTS_X509_STORE_LIST 1
