import ctypes, sys
L = ctypes.CDLL(sys.argv[1]); D = ctypes.c_double; I = ctypes.c_int64
L.stats_mean.argtypes = [ctypes.POINTER(D), I, ctypes.POINTER(D)]; L.stats_counter_new.restype = ctypes.c_void_p
L.stats_counter_add.argtypes = [ctypes.c_void_p, I]; L.stats_counter_add.restype = I; L.stats_counter_free.argtypes = [ctypes.c_void_p]
out = D(); ok = L.stats_mean((D * 3)(1, 2, 6), 3, out) == 0 and out.value == 3 and L.stats_mean(None, 0, out) == 1
c = L.stats_counter_new(); L.stats_counter_add(c, 5); ok &= L.stats_counter_add(c, 7) == 12; L.stats_counter_free(c); print("ok" if ok else "WRONG"); sys.exit(not ok)
