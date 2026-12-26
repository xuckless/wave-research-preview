#include <stdint.h>
/// Calls `f` on this thread as soon as it has one of the places, and gives what that gives.
int64_t in_place(int64_t (*f)(const uint8_t *path, int64_t len, uint8_t *out, int64_t room), const uint8_t *path, int64_t len, uint8_t *out, int64_t room);
