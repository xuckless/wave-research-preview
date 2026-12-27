#!/usr/bin/env python3
"""A short summary of the record of a run: summary.py [FOLDER], or the newest below runs/."""
import csv, glob, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
# What is shown, and how it is written.
SHOWN = [("rss_kb", "memory KB"), ("fds", "open files"), ("threads", "threads")]


def slope(rows, column):
    """By the hour, by least squares."""
    xs, ys = [float(r["up_s"]) / 3600 for r in rows], [float(r[column]) for r in rows]
    mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
    over = sum((x - mx) ** 2 for x in xs)
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / over if over else 0.0


def span(rows, column):
    values = [int(r[column]) for r in rows]
    return f"{min(values)}..{max(values)}"


def read(folder, name):
    path = os.path.join(folder, name)
    if not os.path.exists(path):
        return []
    with open(path) as f:
        return f.read().splitlines()


def main():
    folder = sys.argv[1] if len(sys.argv) > 1 else max(glob.glob(os.path.join(HERE, "runs", "*")), key=os.path.getmtime)
    print(folder, *read(folder, "run.txt"), sep="\n")
    for path in sorted(glob.glob(os.path.join(folder, "record-*.csv"))):
        name = os.path.basename(path)[7:-4]
        with open(path) as f:
            rows = list(csv.DictReader(f))
        if not rows:
            print(f"{name}: no record yet")
            continue
        end = float(rows[-1]["up_s"])
        first = [r for r in rows if float(r["up_s"]) <= 3600]
        last = [r for r in rows if float(r["up_s"]) > end - 3600]
        # The first five minutes warm up, and would tilt the slope of a short run.
        later = [r for r in rows if float(r["up_s"]) > 300]
        later = later if len(later) > 2 else rows
        now = rows[-1]
        print(f"{name}: {end / 3600:.2f} h, {now['requests']} requests, {now['wrong']} wrong, {now['restarts']} restarts, "
              f"processor {now['cpu_s']} s, peak {now['peak_kb']} KB, asleep {now['slept_s']} s")
        for column, words in SHOWN:
            print(f"  {words}: first hour {span(first, column)}, last hour {span(last, column)}, slope {slope(later, column):+.1f} an hour")
    odd = read(folder, "odd.txt")
    print(f"odd: {len(odd)} lines", *[line[:200] for line in odd[:10]], sep="\n  ")
    print(*read(folder, "end.txt") or ["not ended"], sep="\n")


main()
