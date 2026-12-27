import json, sys
what, path, n = sys.argv[1:4]; data = open(path, "rb").read(); total = 0
if what == "values":
    for _ in range(int(n)): total += len(json.loads(data))
elif what == "write":
    v = json.loads(data)
    for _ in range(int(n)): total += len(json.dumps(v, ensure_ascii=False, separators=(",", ":")).encode())
print(total)
