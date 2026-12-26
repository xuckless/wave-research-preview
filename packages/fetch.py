"""Takes the C sources of a package from GitHub, unchanged, and says in its ORIGIN where they come from.

  python3 packages/fetch.py NAME                       whether the files here are those of the commits that ORIGIN names
  python3 packages/fetch.py NAME RELEASE [REPOSITORY]  takes those of another release in their place. REPOSITORY says of which, if there are several

A package that needs only some of the files, or more around them, says so in `packages/NAME.py`. It needs `gh`. Look for open
advisories first, and run the tests of the package afterwards. Nobody needs this to build the package.
"""
import hashlib, importlib, io, json, os, re, shutil, subprocess, sys, tarfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True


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


def present(folder, places):
    paths = [os.path.join(folder, p) for p in places]
    inside = [os.path.join(d, f) for p in paths for d, _, names in os.walk(p) for f in names]
    return {os.path.relpath(p, folder): open(p, "rb").read() for p in inside + [p for p in paths if os.path.isfile(p)]}


def content(files):
    """The hash that `wave` takes of a package, here of the files that are copied."""
    lines = [f"{hashlib.sha256(data).hexdigest()} {len(data)} {name}\n" for name, data in sorted(files.items(), key=lambda f: f[0].encode())]
    return hashlib.sha256(("wave content 1\n" + "".join(lines)).encode()).hexdigest()


def main():
    name, release, of = (sys.argv[1:] + [None] * 2)[:3]
    folder = os.path.join(HERE, name)
    # One part for each repository, all behind the line that says where it is.
    head, *parts = re.split(r"^(?=From )", open(os.path.join(folder, "ORIGIN")).read(), flags=re.M)
    says = lambda part, key: re.search(rf"^{key} +(.+)$", part, re.M)[1]
    repositories = [says(p, "From").removeprefix("https://github.com/") for p in parts]
    if release and (of or repositories[0]) not in repositories or release and not of and len(parts) > 1:
        sys.exit(f"which of {', '.join(repositories)}?")
    owner, files, places = {}, {}, set()
    for i, (repository, part) in enumerate(zip(repositories, parts)):
        commit = says(part, "Commit")
        if release and repository == (of or repository):
            commit = json.loads(github(f"repos/{repository}/commits/{release}"))["sha"]
            for key, value in [("Release", release), ("Commit", commit)]:
                parts[i] = re.sub(rf"^({key} +).*$", rf"\g<1>{value}", parts[i], flags=re.M)
        copied = [tuple(pair.split(" as ")) for pair in says(part, "Copied").split(", ")]
        new = fetched(repository, commit, copied)
        places |= {target for _, target in copied}
        owner |= dict.fromkeys(new, i)
        files |= new
    ours = {}
    if os.path.exists(os.path.join(HERE, name + ".py")):
        licences = {n: files.pop(n) for n in list(files) if os.path.basename(n).startswith(("LICENSE", "NOTICE"))}
        files, ours = importlib.import_module(name).around(files)
        # The licence of a folder stays if a file from there does.
        files |= {n: data for n, data in licences.items() if any(f.startswith(os.path.dirname(n)) for f in files)}
        places |= {p.split("/")[0] for p in ours}
    contents = [content({n: data for n, data in files.items() if owner[n] == i}) for i in range(len(parts))]
    wanted = files | ours
    if not release:
        here = present(folder, places)
        differ = sorted(n for n in wanted.keys() | here.keys() if wanted.get(n) != here.get(n))
        print("\n".join(differ + [f"{len(files)} files, {len(ours)} around them, {len(differ)} differ"]))
        return int(bool(differ) or contents != [says(p, "Content") for p in parts])
    for place in places:
        path = os.path.join(folder, place)
        shutil.rmtree(path) if os.path.isdir(path) else os.path.exists(path) and os.remove(path)
    for path, data in wanted.items():
        os.makedirs(os.path.dirname(os.path.join(folder, path)), exist_ok=True)
        with open(os.path.join(folder, path), "wb") as f:
            f.write(data)
    parts = [re.sub(r"^(Content +).*$", rf"\g<1>{c}", p, flags=re.M) for p, c in zip(parts, contents)]
    with open(os.path.join(folder, "ORIGIN"), "w") as f:
        f.write(head + "".join(parts))
    print(f"{len(files)} files, {len(ours)} around them")


sys.exit(main())
