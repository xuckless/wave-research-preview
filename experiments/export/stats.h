/* Written by wave build --lib. Do not edit. */
#pragma once
#include <stdint.h>
#ifdef __cplusplus
#define WAVE_RESTRICT
extern "C" {
#else
#define WAVE_RESTRICT restrict
#endif
typedef enum { stats_ok = 0, stats_err_empty = 1, stats_err_too_long = 2 } stats_err;
typedef struct { double x, y; } stats_point;
typedef struct stats_counter stats_counter;                       /* owned by Wave */
int64_t stats_add(int64_t a, int64_t b);                          /* may trap */
int32_t stats_mean(const double *v, int64_t v_len, double *out);  /* returns a stats_err */
void stats_shift(stats_point *WAVE_RESTRICT p, const stats_point *WAVE_RESTRICT by);
stats_counter *stats_counter_new(void);                           /* free with stats_counter_free */
int64_t stats_counter_add(stats_counter *c, int64_t n);           /* may trap */
void stats_counter_free(stats_counter *c);
#ifdef __cplusplus
}
#endif
