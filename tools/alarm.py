"""What a test starts ends by itself, also when the test was ended in the middle and nobody is left who would do it."""
import signal


def after(seconds):
    """For `preexec_fn`. The alarm stays when another program takes the place of this one. What that one forks has none."""
    return lambda: signal.alarm(seconds)
