"""Until stop() is called, swaps box/upload between a regular file and a link to ../secret.txt, and the folder box/sub
between a real one and a link to ../vault. Used by run.py, only inside the temporary copy of this folder that it runs in."""
import ctypes
import os
import sys
import threading

LIBC = ctypes.CDLL(None, use_errno=True)


def start(folder):
    box = os.path.join(folder, "box")
    upload, plain, link, sub, aside = (os.path.join(box, name) for name in ("upload", ".plain", ".link", "sub", ".sub"))
    # run.py starts this twice in one folder.
    if not os.path.lexists(aside):
        os.symlink("../vault", aside)
    stop = threading.Event()

    def swap_file():
        with open(plain, "w") as f:
            f.write("harmless\n")
        os.replace(plain, upload)
        os.symlink("../secret.txt", link)
        os.replace(link, upload)

    def swap_folder():
        # `rename` cannot put a link in the place of a folder. These exchange the two names in one step.
        if sys.platform == "darwin":
            LIBC.renamex_np(sub.encode(), aside.encode(), 2)
        else:
            LIBC.renameat2(-100, sub.encode(), -100, aside.encode(), 2)

    def repeat(swap):
        while not stop.is_set():
            swap()

    threads = [threading.Thread(target=repeat, args=(swap,), daemon=True) for swap in (swap_file, swap_folder)]
    for thread in threads:
        thread.start()
    return lambda: (stop.set(), [thread.join() for thread in threads])
