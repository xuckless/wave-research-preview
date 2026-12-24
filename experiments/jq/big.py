"""Writes a JSON file of about MEGABYTES: a list of records like those a web service returns.

usage: big.py MEGABYTES > FILE
"""
import json
import random
import sys

r = random.Random(1)
words = "alpha beta gamma delta caf\u00e9 \u65e5\u672c quoted\"text line\nbreak north south".split(" ")
size, first = 0, True
print("[", end="")
while size < float(sys.argv[1]) * 1e6:
    record = {
        "id": r.randrange(10 ** 9),
        "name": " ".join(r.choices(words, k=3)),
        "active": r.random() < 0.5,
        "score": round(r.random() * 100, 4),
        "parent": None,
        "tags": r.choices(words, k=r.randrange(5)),
        "place": {"lat": round(r.uniform(-90, 90), 6), "lon": round(r.uniform(-180, 180), 6)},
    }
    # Half the texts are escaped as ASCII, as many writers do.
    text = json.dumps(record, ensure_ascii=r.random() < 0.5, separators=(",", ":"))
    print("" if first else ",", text, sep="", end="\n")
    size, first = size + len(text.encode()) + 2, False
print("]")
