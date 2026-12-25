"""The processor time of a whole process, for `run.py` and `rivals.py`."""
import os, subprocess, sys

TIMEOUT = 60


def once(*command):
    """Milliseconds of the user and the system, and the numbers that it printed."""
    # `ulimit` stops a run that hangs, and the shell gives way to the program.
    run = subprocess.Popen(["sh", "-c", f'ulimit -t {TIMEOUT}; exec "$@"', "sh", *command], stdout=subprocess.PIPE, text=True)
    out = run.stdout.read()
    _, status, used = os.wait4(run.pid, 0)
    run.returncode = os.waitstatus_to_exitcode(status)
    if run.returncode:
        sys.exit(f"{command} ended with {run.returncode}")
    return (used.ru_utime + used.ru_stime) * 1000, [float(n) for n in out.split()]
