"""Swaps box/upload between a regular file and a link to ../secret.txt until stop() is called. Used by run.py, only
inside the temporary copy of this folder that it runs in."""
import os
import threading


def start(folder):
    box = os.path.join(folder, "box")
    plain, link, target = os.path.join(box, ".plain"), os.path.join(box, ".link"), os.path.join(box, "upload")
    stop = threading.Event()

    def run():
        while not stop.is_set():
            with open(plain, "w") as f:
                f.write("harmless\n")
            os.replace(plain, target)
            if os.path.lexists(link):
                os.unlink(link)
            os.symlink("../secret.txt", link)
            os.replace(link, target)

    thread = threading.Thread(target=run, daemon=True)
    thread.start()
    return lambda: (stop.set(), thread.join())
