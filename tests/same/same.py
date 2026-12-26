"""What modules of the library say to random and to awkward input, against Python's own: `binary`, `lines`,
`paths`, `url`, `csv`, `checksums` and `dates`, whose zones are the files of this system.

  python3 tests/same/same.py [CASES] [SEED]    so many for each function, 2000 if it is not said

`cargo build` comes first.
"""
import calendar, csv, ctypes, email.utils, functools, hashlib, hmac, io, ipaddress, math, os, posixpath, random, re, struct, subprocess, sys, tempfile, urllib.parse, zoneinfo
from datetime import MAXYEAR, date, datetime, timedelta, timezone
from pathlib import PurePosixPath

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.append(os.path.join(ROOT, "tools"))
import cache

WAVE = os.environ.get("WAVE", os.path.join(ROOT, "target", "debug", "wave"))


def text(letters, most):
    return "".join(random.choices(letters, k=random.randint(0, most)))


def path():
    return text(["/", "/", ".", "..", "a", "b", "é", "a.b", ".a", "//"], 8)


def plain(p):
    """Two at the front mean something of their own to Python."""
    return re.sub("^/+", "/", p)


def folder(p):
    above = posixpath.dirname(p.rstrip("/"))
    return above if above.strip("/") else "/" if p.startswith("/") else "."


def relative(folder, p):
    if folder.startswith("/") != p.startswith("/"):
        return "none"
    # Python puts the working folder in front of both. Deep enough, no `..` leads out of this one.
    base = "" if p.startswith("/") else "/w" * 40 + "/"
    way = posixpath.relpath(plain(base + p), plain(base + folder))
    return "none" if "w" in way else way


def numbers(v):
    return "".join("%d %d %d %s " % (*struct.unpack(order + "HiQ", v), v.hex()) for order in "<>")


def fraction():
    """Of any size, and often one that `f32` has to round."""
    x = random.choice([lambda: struct.unpack("d", random.randbytes(8))[0], lambda: struct.unpack("f", random.randbytes(4))[0], lambda: random.uniform(-9, 9), lambda: random.choice([0.0, -0.0, 5e-324, 1e-45])])()
    return repr(x) if math.isfinite(x) else "0.1",


def fractions(s):
    x = float(s)
    single = ctypes.c_float(x).value
    return "".join(f"{struct.pack(order + 'df', x, single).hex()} true true " for order in "<>")


def varint(v):
    value = 0
    for i, b in enumerate(v):
        value |= (b & 127) << 7 * i
        if value >> 64:
            return "too_large"
        if b < 128:
            return f"{value} {i + 1} {(value >> 1) ^ -(value & 1)}"
        if i == 9:
            return "too_large"
    return "cut_short"


def lines(v, how):
    most, out = int(how.split()[1]), ""
    for i, whole in enumerate(re.findall(rb"[^\n]*\n|[^\n]+$", v), 1):
        line = re.sub(rb"\r?\n$", b"", whole)
        if len(line) > most:
            return f"{out}too_long({i})"
        out += f"{i}:{line.hex()}:{whole.hex()} "
    return out


def table():
    """Mostly right, and often with ends of lines and separators in quotes."""
    separator = random.choice(",;\t")
    letters = ["a", "é", " ", "\ufeff", ",", ";", "\t"]
    plain = lambda: "".join(c for c in text(letters, 3) if c != separator)
    quoted = lambda: '"' + text([*letters, '""', "\n", "\r\n", "\r"], 5) + '"'
    out = "".join(separator.join(random.choice([plain, plain, quoted])() for _ in range(random.randint(1, 4))) + random.choice(["\n", "\r\n"]) for _ in range(random.randint(0, 5)))
    out = out[:random.choice([len(out), len(out), random.randint(0, len(out))])]
    for _ in range(random.choice([0, 0, 0, 1])):
        at = random.randint(0, len(out))
        out = out[:at] + random.choice(['"', "\r", "a"]) + out[at:]
    return out, f"{random.randint(1, 9)} {separator}"


def rows(s, how):
    """Python takes a quote in the middle of a field for itself, `"a"b` for `ab`, a quote that nothing ends for ended, and a carriage return for the end of
    a row. RFC 4180 has none of these, and here they are refused. An empty line is no field to Python, and an empty one to the RFC."""
    separator = how[-1]
    s = s.removeprefix("\ufeff")
    field = rf'(?:"(?:[^"]|"")*+"|[^"\r\n{separator}]*+)'
    if not re.fullmatch(rf"(?:{field}(?:{separator}{field})*+(?:\r?\n|$))*+", s):
        return "refused"
    found = [row or [""] for row in csv.reader(io.StringIO(s, newline=""), delimiter=separator, strict=True)]
    out = io.StringIO(newline="")
    # What begins with the mark gets quotes, so that it is not taken for that of the file.
    csv.writer(out, delimiter=separator).writerows([f.replace("\ufeff", '"mark"', 1) if f.startswith("\ufeff") else f for f in row] for row in found)
    again = out.getvalue().replace('"""mark""', '"\ufeff')
    return "".join(f"<{'|'.join(row)}>" for row in found) + again


def pattern():
    return text(["*", "**", "?", "a", "b", "é", "/", "/", "[ab]", "[!a]", "[a-é]", ".", "**/"], 7)


def usable(p, s):
    """Python takes `**` for a star where it is not all of a part, passes over a part that is empty or `.`, and lets `[!a]` be a `/`."""
    return ("[!a]" not in p or "/" not in s) and all(part not in ("", ".") and ("**" not in part or part == "**") for part in p.split("/"))


def matches(p, s):
    return str(PurePosixPath(s).full_match(p)).lower()


# The grammar of RFC 3986, but for the host. No `http` goes without one, and only `read_with_user` takes a user.
PLAIN = r"(?:[A-Za-z0-9._~!$&'()*+,;=@:-]|%[0-9A-Fa-f]{2})"
ADDRESS = re.compile(rf"(?:([A-Za-z][A-Za-z0-9+.-]*):|(?![^/?#]*:))(?://([^/?#]*)(?=[/?#]|$)|(?!//))((?:{PLAIN}|/)*)(?:\?((?:{PLAIN}|[/?])*))?(?:#((?:{PLAIN}|[/?])*))?")
USUAL = {"http": 80, "https": 443, "ws": 80, "wss": 443}


def is_host(h):
    """No text that some system takes for a number, unless it is the plain form of that."""
    if h.startswith("["):
        try:
            return bool(ipaddress.IPv6Address(h[1:-1])) or True if h.endswith("]") and "%" not in h else False
        except ValueError:
            return False
    name = h.removesuffix(".")
    if not re.fullmatch(r"[A-Za-z0-9_-]+(\.[A-Za-z0-9_-]+)*", name):
        return False
    if not re.fullmatch(r"\d+|0[xX][0-9a-fA-F]*", name.split(".")[-1]):
        return True
    try:
        return bool(ipaddress.IPv4Address(h)) or True
    except ValueError:
        return False


def split(s):
    """Scheme, authority, path, query and fragment, or nothing where the address is refused."""
    m = ADDRESS.fullmatch(s)
    if not m:
        return None
    scheme, there = (m[1] or "").lower(), m[2] is not None
    host, colon, port = re.fullmatch(r"(\[[^\]]*\]|[^:\]]*|.*)(:?)(.*)", m[2] or "", re.S).groups()
    if there and ((host and not is_host(host)) or ((colon or port) and not (host and re.fullmatch("[1-9][0-9]{0,4}", port) and int(port) < 65536))):
        return None
    if scheme in USUAL and not host:
        return None
    return scheme, m[2].lower() if there else None, *m.group(3, 4, 5)


def put(scheme, authority, path, query, fragment):
    return (scheme and scheme + ":") + ("" if authority is None else "//" + authority) + path + ("" if query is None else "?" + query) + ("" if fragment is None else "#" + fragment)


def address(pieces=9):
    whole = [random.choice(["http", "HTTPS", "ws", "ftp", "a+b", "1a", ""]) + ":", "//"] if random.random() < 0.7 else []
    hosts = ["a.com", "A.b", "127.0.0.1", "127.1", "0x7f.1", "1.2.3.04", "1.2.3.4.", "[::1]", "[1:2:3:4:5:6:7:8]", "[1::2::3]", "[::1.2.3.4]", "[1:2:3::4:5:6:7]", "[fe80::1%25a]", "a_b-c", "a..b", "a.", "a,b", "%41", "u@a", "[::g]", ""]
    if whole and random.random() < 0.9:
        whole += [random.choice(hosts), random.choice(["", "", "", ":80", ":0", ":65535", ":65536", ":", ":8a", ":080"])]
    more = ["/", "/", "/", ".", "..", "a", "b", "é", "%41", "%2F", "%2e", "%C3%A9", "%ff", "%4", "?", "#", "=", "&", ";", ":", "@", "+", "//", "\\", " ", "\n", "|", "["]
    # Mostly what may stand there.
    good = [m for m in more if m not in ("é", "%4", "\\", " ", "\n", "|", "[")]
    return "".join(whole) + text(good if random.random() < 0.8 else more, pieces)


def to_join():
    """Both mostly in order, since one that is refused says nothing of the way."""
    way = lambda most: text(["/", "/", "/", ".", "..", "../", "./", "a", "b;c", "%2e", ":"], most)
    ends = lambda: random.choice(["", "", "?", "?a/../b", "#", "#a", "?a#../b"])
    base = random.choice(["http://a.b", "https://A:81", "ftp://[::1]", "x:", "x:a", "file://", "//a", ""])
    return base + "/" * (base[-1:] != "a") + way(6) + ends(), random.choice(["", "", "", "", "//c", "x:", "http:", "ws://d/"]) + way(9) + ends()


def parts(s):
    found = split(s)
    if not found:
        return "refused"
    seen, (scheme, authority, path, query, fragment) = urllib.parse.urlsplit(s), found
    port = seen.port or USUAL.get(scheme)
    # Python leaves the brackets out.
    host = re.sub(r":\d*$", "", authority or "")
    assert (seen.scheme, seen.netloc.lower(), seen.path, seen.query, seen.fragment, seen.hostname or "") == (scheme, authority or "", path, query or "", fragment or "", host.strip("[]")), f"Python reads {s!r} as {seen}"
    return " ".join([put(*found), scheme, host, str(port), path, query or "", fragment or ""])


def without_dots(path):
    """RFC 3986, 5.2.4, as it stands there."""
    out = ""
    while path:
        if path.startswith("../"):
            path = path[3:]
        elif path.startswith("./") or path.startswith("/./"):
            path = path[2:]
        elif path == "/.":
            path = "/"
        elif path.startswith("/../") or path == "/..":
            path, out = "/" + path[4:], out[:out.rfind("/")] if "/" in out else ""
        elif path in (".", ".."):
            path = ""
        else:
            end = path.find("/", 1) if "/" in path[1:] else len(path)
            out, path = out + path[:end], path[end:]
    return out


def joined(a, b):
    base, to = split(a), split(b)
    if not base or not to:
        return "refused"
    if not base[0]:
        return "refused"
    scheme, authority, path, query, fragment = to
    if not scheme:
        scheme = base[0]
        if authority is None:
            authority = base[1]
            if not path:
                path, query = base[2], base[3] if query is None else query
            elif path.startswith("/"):
                path = without_dots(path)
            else:
                path = without_dots("/" + path if base[1] is not None and not base[2] else base[2][:base[2].rfind("/") + 1] + path)
        else:
            path = without_dots(path)
    else:
        path = without_dots(path)
    whole = put(scheme, authority, path, query, fragment)
    if authority is None and path.startswith("//") or not split(whole):
        return "refused"
    # Python drops empty parts and an empty query, leaves dots where the scheme is written, and keeps the fragment for nothing at all.
    if b and base[0] in USUAL and not to[0] and base[1] and "//" not in (a.split("//", 1) + [""])[1] + b and not re.search(r"[?#](#|$)", a + " " + b + " ") and a[-1] not in "?#" and b[-1] not in "?#" and "?#" not in a + b:
        python = urllib.parse.urljoin(put(*base), b)
        assert python == whole, f"Python joins {a!r} and {b!r} to {python!r}, and the RFC to {whole!r}"
    return whole


def pairs(s):
    try:
        found = urllib.parse.parse_qsl(s, keep_blank_values=True, errors="strict", max_num_fields=None)
    except UnicodeDecodeError:
        return "refused"
    return "refused" if re.search("%(?![0-9A-Fa-f]{2})", s) else "&".join(urllib.parse.quote(n, safe="") + "=" + urllib.parse.quote(v, safe="") for n, v in found)


HASHES = ["md5", "sha1", "sha256", "sha384", "sha512"]


def to_hash():
    """What comes in pieces, with a size close to that of some blocks as often as not."""
    size = random.choice([random.randint(0, 600), random.randint(1, 5) * 64 - random.choice([0, 1, 8, 9, 16, 17])])
    return random.randbytes(size), f"{random.choice([1, 63, 64, 65, 127, 128, 129, 1000])} {random.randint(0, 150)}"


def hashes(v, how):
    """The digests, and those with the first bytes as the key."""
    key = v[:int(how.split()[1])]
    return " ".join([hashlib.new(h, v).hexdigest() for h in HASHES] + [hmac.digest(key, v, h).hex() for h in HASHES[1:]])


UTC, SECOND = timezone.utc, timedelta(seconds=1)
EPOCH = datetime(1970, 1, 1, tzinfo=UTC)


def whole(t):
    """Seconds since 1970."""
    return (t - EPOCH) // SECOND


def any_day():
    """Often at the end of a month, and in all years there are."""
    year, month = random.choice([random.randint(1, 9999), random.randint(1890, 2110)]), random.randint(1, 12)
    return date(year, month, random.choice([1, 28, calendar.monthrange(year, month)[1], random.randint(1, 28)]))


def any_moment(first=1, last=9999):
    d = any_day()
    return datetime(min(max(d.year, first), last), d.month, min(d.day, 28), random.choice([0, 23, random.randint(0, 23)]), random.randint(0, 59), random.choice([0, 59, random.randint(0, 59)]), tzinfo=UTC)


def days():
    d = any_day()
    return "x", f"{d.year} {d.month} {d.day} {random.choice([1, -1, 1000, -1000, 4000000]) * random.randint(0, 40)} {random.choice([1, 12, 400]) * random.randint(-14, 14)}"


def day(_, asked):
    year, month, d, more, months = map(int, asked.split())
    here = date(year, month, d)
    try:
        later = here + timedelta(more)
    except OverflowError:
        later = "out_of_range"
    y, m = divmod(year * 12 + month - 1 + months, 12)
    then = date(y, m + 1, min(d, calendar.monthrange(y, m + 1)[1])) if 1 <= y <= MAXYEAR else "out_of_range"
    return f"{here} {here.strftime('%A').lower()} {later} {then} {(date(2000, 1, 1) - here).days}"


def written(_, asked):
    seconds, nanos, offset = map(int, asked.split())
    try:
        t = (EPOCH + seconds * SECOND).astimezone(timezone(offset * SECOND))
    except OverflowError:
        return "out_of_range"
    digits = f"{nanos:09}"
    while digits.endswith("000"):
        digits = digits[:-3]
    return f"{t:%Y-%m-%dT%H:%M:%S}".zfill(19) + ("." + digits if digits else "") + f"{t:%z}"[:3] + ":" + f"{t:%z}"[3:]


def rfc3339():
    return "x", f"{whole(any_moment())} {random.choice([0, 5, 120, 999]) * random.choice([1, 1000, 1000000])} {60 * random.choice([0, 0, random.randint(-1439, 1439)])}"


def said_date():
    """Right in its form, and often no date."""
    d = any_day()
    time = f"{random.choice([24, *range(24)]):02}:{random.choice([60, *range(60)]):02}:{random.choice([60, *range(60)]):02}"
    return f"{random.choice([0, d.year]):04}-{random.choice([d.month, 0, 13, d.month]):02}-{random.choice([d.day, 0, 29, 30, 31, 32]):02}{random.choice('Tt')}{time}{random.choice(['', '.5', '.000001'])}{random.choice(['Z', 'z', '-00:00', '+14:00', '-09:30'])}", ""


def read_date(s, _):
    shown = [int(n) for n in re.findall(r"\d+", s[:19])]
    try:
        t = datetime(*shown, tzinfo=UTC)
    except ValueError:
        return "out_of_range" if shown[0] == 0 else "no_such_date"
    zone = re.search(r"([Zz]|[+-]\d\d:\d\d)$", s).group()
    offset = 0 if zone in "Zz" else int(zone[0] + "1") * (int(zone[1:3]) * 3600 + int(zone[4:]) * 60)
    fraction = re.search(r"\.(\d+)", s)
    return f"{whole(t) - offset} {int(fraction.group(1).ljust(9, '0')) if fraction else 0} {offset}"


def http():
    now = any_moment(200, 9900)
    # Around the end of the 50 years, and anywhere.
    t = random.choice([lambda: now.replace(day=1, year=now.year + 50) + random.randint(-90000, 90000) * SECOND, lambda: any_moment(now.year - 49, now.year + 49)])()
    form = random.choice([lambda: email.utils.format_datetime(t, usegmt=True), lambda: f"{t:%A, %d-%b-%y %H:%M:%S} GMT", lambda: t.ctime()])()
    return form, str(whole(now))


def read_http(s, now):
    now = EPOCH + int(now) * SECOND
    if "-" not in s:
        t = email.utils.parsedate(s)
        year = int(re.search(r"\d{4}", s).group())
        t = datetime(year, *t[1:6], tzinfo=UTC)
    else:
        # The last year with these digits that is not more than 50 years ahead.
        day, month, short, hour, minute, second = re.split("[- :]", s.split(", ")[1])[:6]
        ahead = (now.year + 50, now.month, now.day, now.hour, now.minute, now.second)
        rest = (list(calendar.month_abbr).index(month), int(day), int(hour), int(minute), int(second))
        year = max(y for y in range(now.year - 100, now.year + 51) if y % 100 == int(short) and (y, *rest) <= ahead)
        try:
            t = datetime(year, *rest, tzinfo=UTC)
        except ValueError:
            return "no_such_date"
        if s.split(",")[0] != f"{t:%A}":
            return "no_such_date"
    return f"{whole(t)} {email.utils.format_datetime(t, usegmt=True)}"


@functools.cache
def zone_files():
    """All of this system that are no link to another one."""
    found = {}
    for name in sorted(zoneinfo.available_timezones()):
        for folder in zoneinfo.TZPATH:
            if os.path.isfile(os.path.join(folder, name)):
                found.setdefault(open(os.path.join(folder, name), "rb").read(), name)
                break
    assert len(found) > 200, "there are no zones"
    return list(found)


@functools.cache
def python_zone(file):
    return zoneinfo.ZoneInfo.from_file(io.BytesIO(file))


def in_zones():
    """Often close to where clocks are set."""
    file = random.choice(zone_files())
    zone, t = python_zone(file), any_moment(2, 9998)
    low, high = t, min(t + random.randint(1, 300) * timedelta(1), datetime(9998, 12, 31, tzinfo=UTC))
    offset = lambda t: t.astimezone(zone).utcoffset()
    if offset(low) != offset(high):
        while high - low > SECOND:
            middle = low + (high - low) // SECOND // 2 * SECOND
            low, high = (middle, high) if offset(middle) == offset(low) else (low, middle)
        t = high + random.choice([-1, 0, random.randint(-8000, 8000)]) * SECOND
    return file, str(whole(t))


def in_zone(file, asked):
    zone, t = python_zone(file), EPOCH + int(asked) * SECOND
    here = t.astimezone(zone)
    offset = here.utcoffset() // SECOND
    # What a clock there shows is asked for once more, and also what it shows in UTC.
    out = f"{here.replace(tzinfo=None).isoformat()} {offset} {here.tzname()}"
    for shown in (here.replace(tzinfo=None), t.replace(tzinfo=None)):
        first, second = (whole(shown.replace(tzinfo=UTC)) - shown.replace(tzinfo=zone, fold=f).utcoffset() // SECOND for f in (0, 1))
        out += f" once({first})" if first == second else f" twice({first}, {second})" if first < second else f" never({second}, {first})"
    return out


def damaged():
    file, asked = in_zones()
    file = bytearray(file)
    for _ in range(random.randint(1, 4)):
        # The counts, or anywhere, or the line at the end.
        at = random.choice([random.randint(20, 43), random.randrange(len(file)), random.randint(max(0, len(file) - 40), len(file) - 1)])
        file[at] = random.choice([0, 1, 127, 128, 255, random.randrange(256), ord("9"), ord(",")])
    return bytes(file[:random.choice([len(file), len(file), random.randrange(len(file))])]), asked


CASES = {
    "numbers": (lambda: (random.randbytes(14),), numbers),
    "fractions": (fraction, fractions),
    "varint": (lambda: (bytes(random.choice([0, 1, 2, 127, 128, 255, 255]) for _ in range(random.randint(0, 12))),), varint),
    "lines": (lambda: (bytes(random.choices(b"ab\xff\r\r\n\n", k=random.randint(0, 40))), f"{random.randint(1, 9)} {random.randint(3, 9)}"), lines),
    "csv": (table, rows),
    "hashes": (to_hash, hashes),
    # Python lets the second one win if it begins with `/`, which is no way to stay below a folder.
    "join": (lambda: (path(), path()), lambda a, b: a if not b.strip("/") and a else a.rstrip("/") + "/" + b.lstrip("/") if a else b),
    "name": (lambda: (path(),), lambda p: posixpath.basename(p.rstrip("/"))),
    "folder": (lambda: (path(),), folder),
    "ending": (lambda: (path(),), lambda p: posixpath.splitext(p)[1]),
    "clean": (lambda: (path(),), lambda p: posixpath.normpath(plain(p))),
    "relative": (lambda: (path(), path()), relative),
    "is_within": (lambda: (path(), path()), lambda a, b: str(relative(a, b) != "none" and relative(a, b).split("/")[0] != "..").lower()),
    "matches": (lambda: next((p, s) for p, s in iter(lambda: (pattern(), posixpath.normpath(text(["a", "b", "é", "/", ".a"], 7)).strip("/")), 0) if usable(p, s) and s not in ("", ".")), matches),
    "address": (lambda: (address(),), parts),
    "joined": (to_join, joined),
    "pairs": (lambda: (text(["a", "b", "=", "=", "&", "&", "+", "%26", "%C3%A9", "%C3", "%+", ";", "%20", "é", "/"], 9),), pairs),
    "day": (days, day),
    "rfc3339": (rfc3339, written),
    "read_date": (said_date, read_date),
    "http": (http, read_http),
    "zone": (in_zones, in_zone),
    # What it says of these is its own affair, but it says it.
    "damaged": (damaged, lambda *_: "held"),
}


def main():
    count, seed = [int(a) for a in sys.argv[1:]] + [2000, 1][len(sys.argv) - 1:]
    random.seed(seed)
    cases = [(f, given, str(says(*given))) for f, (make, says) in CASES.items() for given in (make() for _ in range(count))]
    raw = lambda x: x if isinstance(x, bytes) else x.encode()
    with tempfile.TemporaryDirectory(prefix="wave_same_") as tmp:
        program, asked = os.path.join(tmp, "same"), os.path.join(tmp, "asked")
        subprocess.run([WAVE, "build", os.path.join(ROOT, "tests", "same", "same.wave"), "--sanitize", "-o", program], check=True)
        with open(asked, "w") as f:
            f.writelines(" ".join(raw(x).hex() for x in (name, *given, "")[:3]) + (" " if len(given) == 0 else "") + "\n" for name, given, _ in cases)
        run = subprocess.run([program, asked], capture_output=True, text=True)
    answers = run.stdout.split("\n")[:-1]
    wrong = [(f, given, want, got) for (f, given, want), got in zip(cases, (bytes.fromhex(a).decode() for a in answers)) if want != got]
    for f, given, want, got in wrong[:20]:
        print(f"{f}{given}: Python says {want!r}, Wave {got!r}")
    print(f"{len(cases)} cases, {len(wrong)} wrong")
    if run.returncode or run.stderr or wrong or len(answers) != len(cases):
        sys.exit(f"ended with {run.returncode} after {len(answers)}: {run.stderr[-2000:]}")


main()
