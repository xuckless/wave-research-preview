// The compiler emits one line like this per extern, so Clang compares the Wave declaration with the real header.
#include "lib.h"
static int32_t (*const check_lib_add)(int32_t, int64_t) = lib_add;   // wrong on purpose
_Static_assert(sizeof(point) == 24, "Wave's layout of point differs from the C one");   // wrong on purpose
