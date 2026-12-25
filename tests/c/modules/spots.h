#include <stdint.h>
enum { spot_most = 100 };
typedef struct { int64_t x, y; } spot;
int64_t spot_far(const spot *at);
int64_t spot_sum(const spot *at);
void spot_flip(spot *at);
