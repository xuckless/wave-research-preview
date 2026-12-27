"""How a tool runs what it looks at, and how it ends. Its last line says what it did, and one that looked at nothing has failed."""
import os, subprocess


def told(command, wave=None, limit=60, **more):
    try:
        p = subprocess.run(command, capture_output=True, text=True, timeout=limit, errors="replace", env={**os.environ, "ASAN_OPTIONS": "detect_stack_use_after_return=1", **more})
    except subprocess.TimeoutExpired:
        return None, "", "it does not end"
    return p.returncode, p.stdout, "\n".join(l for l in p.stderr.split("\n") if not l.startswith("    in `"))


def over(looked, wrong, line):
    """Says what is `wrong` and then `line`. True, which is a failure for `sys.exit`, for a mistake and also when `looked` is zero."""
    print("\n".join([*wrong, line]))
    if not looked: print("NOTHING WAS CHECKED")
    return bool(wrong) or not looked
