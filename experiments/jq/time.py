"""Times the tool against `jq` and Node on one file. Prints the median of five runs and the most memory used.

usage: time.py TOOL FILE
"""
import json
import statistics
import subprocess
import sys
import time

tool, path = sys.argv[1:]
RUNS = 5
NODE = 'const d = JSON.parse(require("fs").readFileSync(process.argv[1], "utf8")); const w = x => process.stdout.write(x + "\\n");'
# The query, and the same work written for Node.
CASES = [
    ("length", "w(d.length)"),
    (".", "w(JSON.stringify(d))"),
    ("map(select(.score > 50)) | length", "w(d.filter(x => x.score > 50).length)"),
    (".[] | .place.lat", "w(d.map(x => x.place.lat).join('\\n'))"),
    ("map({id, n: (.tags | length)})", "w(JSON.stringify(d.map(x => ({id: x.id, n: x.tags.length}))))"),
]


def measure(command):
    times, most = [], 0
    for _ in range(RUNS):
        start = time.perf_counter()
        p = subprocess.run(["/usr/bin/time", "-l", *command], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, check=True)
        times.append(time.perf_counter() - start)
        most = max(most, int(next(l for l in p.stderr.splitlines() if "maximum resident" in l).split()[0]))
    return f"{statistics.median(times):5.2f} s {most / 1e6:5.0f} MB"


print(f"{'query':36} {'this tool':17} {'jq':17} node")
for query, node in CASES:
    tools = [[tool, "-c", query, path], ["jq", "-c", query, path], ["node", "-e", NODE + node, path]]
    print(f"{query:36}", *(f"{measure(c):17}" for c in tools))
