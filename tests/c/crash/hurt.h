// C that goes wrong as it is told, for crash.py.
#include <stddef.h>
#include <stdint.h>

/// Each does a harm of its own, and gives the number back where that ends nothing.
int hurt(int how);
/// Goes wrong once `n` is 2.
int hurt_third(int n);
/// Nobody may touch these bytes from now on.
void hurt_lock(uint8_t *bytes, size_t count);
/// Calls back on this thread or on one of its own, and with numbers that are not there.
void hurt_back(void (*f)(int), int n);
void hurt_apart(void (*f)(int), int n);
void hurt_list(void (*f)(const uint8_t *bytes, int64_t count));
