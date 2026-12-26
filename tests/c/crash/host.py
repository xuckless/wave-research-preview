# Python calls the library, before and after its own `faulthandler` begins to listen.
import ctypes, faulthandler, sys

library, listens, how = ctypes.CDLL(sys.argv[1]), sys.argv[2], int(sys.argv[3])
if listens == "first": faulthandler.enable()
if listens != "untold": library.given_tell_crashes()
if listens == "last": faulthandler.enable()
library.given_harm(how) if how >= 0 else library.given_half(ctypes.c_int64(how))
