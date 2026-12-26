# Python calls the library, before and after its own `faulthandler` begins to listen.
import ctypes, faulthandler, sys

library, listens, how = ctypes.CDLL(sys.argv[1]), sys.argv[2], int(sys.argv[3])
if listens == "first": faulthandler.enable()
if listens != "untold": library.given_tell_crashes()
if listens == "last": faulthandler.enable()
if how == -4:
    # A trap here is one failed call, and Python goes on.
    half = ctypes.c_int64(7)
    library.given_last_trap.restype = ctypes.POINTER(ctypes.c_char_p)
    assert library.given_half_of(ctypes.c_int64(3), ctypes.byref(half)) == -1 and half.value == 7
    assert b"`half_of` is false" in library.given_last_trap()[0]
    assert library.given_half_of(ctypes.c_int64(8), ctypes.byref(half)) == 0 and half.value == 4
    sys.exit()
library.given_harm(how) if how >= 0 else library.given_half(ctypes.c_int64(how))
