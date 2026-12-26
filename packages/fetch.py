"""Takes the C sources of a package from GitHub, unchanged, and says in its ORIGIN where they come from.

  python3 packages/fetch.py NAME          whether the files here are those of the commit that ORIGIN names
  python3 packages/fetch.py NAME RELEASE  takes those of another release in their place

It needs `gh`. Look for open advisories first, and run the tests of the package afterwards. Nobody needs this to build the package.
"""
import hashlib, io, json, os, re, shutil, subprocess, sys, tarfile

HERE = os.path.dirname(os.path.abspath(__file__))


def github(path):
    return subprocess.run(["gh", "api", path], check=True, capture_output=True).stdout


def fetched(repository, commit, copied):
    """The bytes of each file that is copied, by its place in the package. Nothing is unpacked, and a link or a name that leads elsewhere is refused."""
    files = {}
    with tarfile.open(fileobj=io.BytesIO(github(f"repos/{repository}/tarball/{commit}"))) as tar:
        for entry in tar:
            there = entry.name.partition("/")[2]
            for source, target in copied:
                if entry.isdir() or there != source and not there.startswith(source + "/"):
                    continue
                name = target + there[len(source):]
                if not entry.isfile() or not re.fullmatch(r"[\w.-]+(/[\w.-]+)*", name) or ".." in name.split("/"):
                    sys.exit(f"{entry.name} is no plain file")
                files[name] = tar.extractfile(entry).read()
    return files


def present(folder, copied):
    paths = [os.path.join(folder, target) for _, target in copied]
    inside = [os.path.join(d, f) for p in paths for d, _, names in os.walk(p) for f in names]
    return {os.path.relpath(p, folder): open(p, "rb").read() for p in inside + [p for p in paths if os.path.isfile(p)]}


def content(files):
    """The hash that `wave` takes of a package, here of the files that are copied."""
    lines = [f"{hashlib.sha256(data).hexdigest()} {len(data)} {name}\n" for name, data in sorted(files.items(), key=lambda f: f[0].encode())]
    return hashlib.sha256(("wave content 1\n" + "".join(lines)).encode()).hexdigest()


def main():
    name, release = (sys.argv[1:] + [None])[:2]
    folder = os.path.join(HERE, name)
    origin = open(os.path.join(folder, "ORIGIN")).read()
    says = lambda key: re.search(rf"^{key} +(.+)$", origin, re.M)[1]
    repository = says("From").removeprefix("https://github.com/")
    copied = [tuple(pair.split(" as ")) for pair in says("Copied").split(", ")]
    commit = json.loads(github(f"repos/{repository}/commits/{release}"))["sha"] if release else says("Commit")
    files = fetched(repository, commit, copied)
    if not release:
        here = present(folder, copied)
        differ = sorted(n for n in files.keys() | here.keys() if files.get(n) != here.get(n))
        return print("\n".join(differ + [f"{len(files)} files, {len(differ)} differ"])) or (differ or content(files) != says("Content")) and 1
    for _, target in copied:
        path = os.path.join(folder, target)
        shutil.rmtree(path) if os.path.isdir(path) else os.path.exists(path) and os.remove(path)
    for path, data in files.items():
        os.makedirs(os.path.dirname(os.path.join(folder, path)), exist_ok=True)
        with open(os.path.join(folder, path), "wb") as f:
            f.write(data)
    for key, value in [("Release", release), ("Commit", commit), ("Content", content(files))]:
        origin = re.sub(rf"^({key} +).*$", rf"\g<1>{value}", origin, flags=re.M)
    with open(os.path.join(folder, "ORIGIN"), "w") as f:
        f.write(origin)
    print(f"{len(files)} files of {release}, {commit}")


sys.exit(main())
