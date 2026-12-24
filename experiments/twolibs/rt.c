__attribute__((visibility("hidden"))) int wave_rt_state = 0;
__attribute__((visibility("hidden"))) int wave_rt_bump(void) { return ++wave_rt_state; }
