#include "spots.h"
int64_t spot_far(const spot *at) { return spot_sum(at); }
int64_t spot_sum(const spot *at) { return at->x + at->y; }
void spot_flip(spot *at) { *at = (spot){at->y, at->x}; }
