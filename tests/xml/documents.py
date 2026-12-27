"""Documents that `xml` reads, at once and in small parts, beside Python's expat, which checks the same rules, and Go's `encoding/xml`,
which checks fewer. What is written again is read by both, and says the same.

  python3 tests/xml/documents.py          the documents below and some thousand changed ones, under the sanitizers
  python3 tests/xml/documents.py SECONDS  more changed ones, for so long
  python3 tests/xml/documents.py FILES    these files

`cargo build` comes first. Without Go the rest is done.
"""
import json, os, random, re, shutil, subprocess, sys, tempfile, time, xml.parsers.expat

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.append(os.path.join(ROOT, "tools"))
import cache

WAVE = os.environ.get("WAVE", os.path.join(ROOT, "target", "debug", "wave"))
XML, XMLNS = "http://www.w3.org/XML/1998/namespace", "http://www.w3.org/2000/xmlns/"
USUAL = [1000, 1 << 16, 1 << 20, 1 << 22]


def tag(local, *attributes, space=""):
    return [[space, local], *([a[0] if isinstance(a[0], list) else ["", a[0]], a[1]] for a in attributes)]


def end(local, space=""):
    return [space, local]


# What each document has in it: the tags with their attributes, the texts, and the ends.
READ = [
    ("<a/>", [tag("a"), end("a")]),
    ("<a></a >\n<!-- - -->\n<?b c?>", [tag("a"), end("a")]),
    ('<?xml version="1.0"?><a/>', [tag("a"), end("a")]),
    ("<?xml version='1.0' encoding='utf-8' standalone='yes' ?>\n<!-- x --><a/>", [tag("a"), end("a")]),
    ('\ufeff<?xml version="1.0" encoding="UTF-8"?><a/>', [tag("a"), end("a")]),
    ("<!DOCTYPE a><a/>", [tag("a"), end("a")]),
    ('<!DOCTYPE plist PUBLIC "-//A//DTD \'" \'http://a.example/"\' ><a/>', [tag("a"), end("a")]),
    ("<!DOCTYPE a SYSTEM 'a.dtd'>\n<a/>", [tag("a"), end("a")]),
    # A text is whole across all that is no tag, and each end of a line is `\n`.
    ("<a>b<!-- c -->&amp;<![CDATA[<d>&amp;]]]]><![CDATA[>]]>e<?f?>&#65;&#x1F600;\r\ng\rh</a>", [tag("a"), "b&<d>&amp;]]>eA\U0001f600\ng\nh", end("a")]),
    ("<a> <b/>\n</a>", [tag("a"), " ", tag("b"), end("b"), "\n", end("a")]),
    ("<a>]]]&gt;]</a>", [tag("a"), "]]]>]", end("a")]),
    ("<a><![CDATA[]]></a>", [tag("a"), end("a")]),
    # Blanks in a value are spaces, but not those by their number.
    ("<a b='1\n2\t3\r\n4&#10;&#9;&#13;' c = \"'&quot;>\" d='&lt;'/>", [tag("a", ("b", "1 2 3 4\n\t\r"), ("c", "'\">"), ("d", "<")), end("a")]),
    ("<é·1 ü.='1'/>", [tag("é·1", ("ü.", "1")), end("é·1")]),
    # Name spaces: by default, with a prefix, hidden and shown again, and not for attributes without a prefix.
    ('<a xmlns="u:1" b="2"><c xmlns=""/><d/></a>', [tag("a", ("b", "2"), space="u:1"), tag("c"), end("c"), tag("d", space="u:1"), end("d", "u:1"), end("a", "u:1")]),
    ('<p:a p:b="1" b="2" xmlns:p="u:1"><p:c xmlns:p="u:2" p:b="3"/><p:c/></p:a>', [tag("a", (["u:1", "b"], "1"), ("b", "2"), space="u:1"), tag("c", (["u:2", "b"], "3"), space="u:2"), end("c", "u:2"), tag("c", space="u:1"), end("c", "u:1"), end("a", "u:1")]),
    ('<a xml:lang="en" xmlns:xml="' + XML + '"/>', [tag("a", ([XML, "lang"], "en")), end("a")]),
    ('<a xmlns:p="a&amp;b"><p:b/></a>', [tag("a"), tag("b", space="a&b"), end("b", "a&b"), end("a")]),
    ("<a:b xmlns:a='x'><a:b xmlns:a='y'></a:b></a:b>", [tag("b", space="x"), tag("b", space="y"), end("b", "y"), end("b", "x")]),
]
MISREAD = [
    ("", "ends too early"), (" ", "ends too early"), ("<a>", "ends too early"), ("<a", "ends too early"), ("<a>b", "ends too early"), ("<!-- a", "ends too early"), ("<a><![CDATA[b", "ends too early"), ("<?a", "ends too early"), ("<a>&am", "nothing else is known here"), ("<", "ends too early"), ("<a/><?b", "ends too early"),
    ("a<b/>", "nothing but remarks"), ("<a/>b", "nothing but remarks"), ("<a/><b/>", "only one element"), ("<a/>&#10;", "nothing but remarks"), ("<![CDATA[a]]><a/>", "only be in an element"), ("</a>", "nothing is open"), ("<a></b>", "`a` has to end first"), ("<a><b></a></b>", "`b` has to end first"), ("<a></a b='1'>", "no end tag"), ("<p:a xmlns:p='u' xmlns:q='u'></q:a>", "has to end first"),
    ("<a>&b;</a>", "nothing else is known here"), ("<a>& b;</a>", "nothing else is known here"), ("<a b='&c;'/>", "nothing else is known here"), ("<a b='&'/>", "nothing else is known here"), ("<a>&#;</a>", "no character"), ("<a>&#0;</a>", "no character"), ("<a>&#x1;</a>", "no character"), ("<a>&#xD800;</a>", "no character"), ("<a>&#xFFFE;</a>", "no character"), ("<a>&#x110000;</a>", "no character"), ("<a>&#99999999999999999999;</a>", "no character"), ("<a>&#X41;</a>", "nothing else is known here"), ("<a>&nbsp;</a>", "nothing else is known here"),
    ('<!DOCTYPE a [<!ENTITY b "c">]><a>&b;</a>', "a DTD) is not read"), ("<!DOCTYPE a [ ]><a/>", "a DTD) is not read"), ("<!DOCTYPE a SYSTEM 'b' []><a/>", "a DTD) is not read"), ("<!DOCTYPE a><!DOCTYPE a><a/>", "only once"), ("<a/><!DOCTYPE a>", "only once"), ("<!DOCTYPE>", "have to follow"), ("<!DOCTYPE a PUBLIC 'b'><a/>", "address in quotes"), ("<!DOCTYPE a PUBLIC '<' 'b'><a/>", "in a public name"), ("<!doctype a><a/>", "the name of an element"),
    ("<a>]]></a>", "ends what did not begin"), ("<!-- a -- b --><a/>", "cannot be in a remark"), ("<!-- a ---><a/>", "cannot be in a remark"), ("<a b='<'/>", "`&lt;`"), ("<a b='1' b='2'/>", "is here twice"), ("<a p:b='1' q:b='2' xmlns:p='u' xmlns:q='u'/>", "is here twice"), ("<a b=1/>", "in quotes"), ("<a b/>", "`=` and a value"), ("<a b='1'c='2'/>", "a blank and the name"), ("<a / >", "has to follow `/`"), ("< a/>", "name of an element"), ("<1/>", "name of an element"), ("<a><b</a>", "a blank and the name"), ("<-a/>", "name of an element"), ("<a b='>", "ends too early"),
    ("<p:a/>", "which name space `p`"), ("<a p:b='1'/>", "which name space `p`"), ("<a xmlns:p='u'/ >", ""), ("<a:b:c xmlns:a='u'/>", "no name with a prefix"), ("<:a/>", "no name with a prefix"), ("<a:/>", "no name with a prefix"), ("<p:1 xmlns:p='u'/>", "no name with a prefix"), ("<a xmlns:p=''/>", "a prefix needs"), ("<a xmlns:='u'/>", "a prefix needs"), ("<a xmlns:xml='u'/>", "are fixed"), ("<a xmlns:p='" + XML + "'/>", "are fixed"), ("<a xmlns='" + XML + "'/>", "are fixed"), ("<a xmlns:xmlns='u'/>", "are fixed"), ("<a xmlns='" + XMLNS + "'/>", "are fixed"),
    (" <?xml version='1.0'?><a/>", "only at the very beginning"), ("<?XML version='1.0'?><a/>", "only at the very beginning"), ("<?xml?><a/>", "only at the very beginning"), ("<?xml encoding='UTF-8'?><a/>", ""), ("<?xml version='2.0'?><a/>", "value is not known"), ("<?xml version='1.0' encoding='latin1'?><a/>", "only UTF-8"), ("<?xml version='1.0' standalone='yes' encoding='UTF-8'?><a/>", "not in this place"), ("<?xml version='1.0' a='b'?><a/>", "not in this place"), ("<? a?><a/>", "a name has to follow"), ("<?a:b?><a/>", "a name has to follow"), ("<?a/?><a/>", "a blank or"),
    ("<a>\x01</a>", "line 1, column 4: this sign"), ("<a>\ufffe</a>", "this sign cannot be"), ("<a b='\x0c'/>", "this sign cannot be"), ("<!--\0--><a/>", "this sign cannot be"), (b"<a>\xff</a>", "not UTF-8"), (b"<a/>\xc3", "not UTF-8"), (b"\xff\xfe<\0a\0/\0>\0", "not UTF-8"), (b"<a>\xed\xa0\x80</a>", "not UTF-8"), ("<a>\r\n é&b;</a>", "line 2, column 3"),
]
LIMITED = [
    ("<a>" * 5 + "</a>" * 5, [4, 100, 100, 100], "more than 4 elements"), ("<a b='" + "c" * 100 + "'/>", [9, 50, 200, 200], "more than 50 bytes"), ("<a " + " " * 10**6, [9, 50, 200, 200], "more than 50 bytes"), ("<a>" + "b" * 60 + "<!-- -->" + "b" * 60 + "</a>", [9, 50, 100, 200], "text has more than 100 bytes"), ("<a><![CDATA[" + "b" * 101, [9, 50, 100, 200], "text has more than 100 bytes"),
    # The address of a name space counts for each name.
    ("<a xmlns='" + "u" * 40 + "'>" + "<a/>" * 10 + "</a>", [9, 100, 100, 200], "in all names, values and texts"), ("<" + "a" * 100, [9, 50, 200, 200], "more than 50 bytes"), ("<?" + "a" * 100, [9, 50, 200, 200], "more than 50 bytes"), ("<?xml " + "a" * 100, [9, 50, 200, 200], "more than 50 bytes"),
]


def of_expat(data):
    """What expat finds, or None where the document is wrong for it."""
    out = []

    def split(name):
        return name.split("\x01") if "\x01" in name else ["", name]

    def words(s):
        if out and isinstance(out[-1], str):
            s = out.pop() + s
        out.append(s)

    p = xml.parsers.expat.ParserCreate(namespace_separator="\x01")
    p.ordered_attributes = True
    p.StartElementHandler = lambda name, more: out.append([split(name), *([split(n), v] for n, v in zip(more[::2], more[1::2]))])
    p.EndElementHandler = lambda name: out.append(split(name))
    p.CharacterDataHandler = words
    try:
        p.Parse(data, True)
        return out
    except (xml.parsers.expat.ExpatError, ValueError, LookupError):
        return None


def run(program, folder, cases):
    path = os.path.join(folder, "cases")
    with open(path, "w") as f:
        f.writelines(json.dumps({"data": d.hex(), "size": n, "limits": limits}) + "\n" for d, n, limits in cases)
    ran = subprocess.run([program, path], capture_output=True, encoding="utf-8")
    lines = [json.loads(line) for line in ran.stdout.split("\n") if line] if ran.returncode == 0 else []
    if len(lines) != len(cases):
        sys.exit(f"{program} ended with {ran.returncode} after {len(lines)} of {len(cases)}: {(ran.stdout + ran.stderr)[-3000:]}")
    return lines


def only_here(data):
    """Whether it is refused here on purpose: a DTD, another encoding, and names that expat takes though the rules do not."""
    return re.search(rb"<!DOCTYPE[^>]*\[|encoding|<\?xml", data) or b"\0" in data


def only_there(data):
    """Whether it has names from the fifth edition of the rules on, which neither of the others knows, or an element that is called
    `xmlns`, for which Go finds no name space."""
    return re.search(rb"[<:]xmlns[^:=]", data) or any(ord(c) > 0x17F for c in data.decode("utf-8", "replace")) or re.search(rb"version\s*=\s*.1\.(?!0\b)", data)


def as_in_go(found):
    """Go leaves the ends of lines and tabs in a value and in the address of a name space, which the rules turn into spaces."""
    return [f if isinstance(f, str) else json.loads(re.sub(r"\\[tnr]", " ", json.dumps(f))) for f in found] if isinstance(found, list) else found


def without_blanks(found):
    return [f for f in found if not isinstance(f, str) or f.strip()]


def compare(program, go, folder, documents, limits=USUAL):
    """How many are taken, and what is wrong."""
    lines = run(program, folder, [(d, 1 << 20, limits) for d in documents])
    parts = run(program, folder, [(d, [1, 2, 7, 100][i % 4], limits) for i, d in enumerate(documents)])
    theirs = run(go, folder, [(d, 0, limits) for d in documents]) if go else [None] * len(documents)
    again = run(go, folder, [((line[1] if isinstance(line, list) else "").encode(), 0, limits) for line in lines]) if go else theirs
    taken, wrong = 0, []
    for data, line, part, other, written in zip(documents, lines, parts, theirs, again):
        expat = of_expat(data)
        if line != part:
            wrong.append(f"at once {str(line)[:300]}, and in parts {str(part)[:300]}: {data[:900]}")
        if isinstance(line, str):
            if expat is not None and not only_here(data):
                wrong.append(f"expat takes {data[:900]}, and here it is {line}")
            continue
        taken += 1
        found, compact, indented = line
        if expat != found and not only_there(data):
            wrong.append(f"expat finds {str(expat)[:300]}, here {str(found)[:300]}: {data[:900]}")
        if go and not only_there(data) and as_in_go(other) != as_in_go(found):
            wrong.append(f"Go finds {str(other)[:300]}, here {str(found)[:300]}: {data[:900]}")
        if not only_there(data) and (of_expat(compact.encode()) != found or without_blanks(of_expat(indented.encode()) or []) != without_blanks(found)) or go and not only_there(data) and written != found:
            wrong.append(f"written again it is {compact[:600]} and {indented[:600]}, in Go {str(written)[:600]}: {data[:900]}")
    return taken, wrong


PIECES = [b"<", b">", b"/>", b"</", b"&", b";", b"&amp;", b"&#13;", b"&#10;", b"&#x3c;", b"'", b'"', b"=", b" ", b"\n", b"\r", b"\r\n", b"\t", b":", b"a", b"b", b"p:", b"xmlns", b"xmlns:p='u'", b" xmlns='v'", b" xmlns=''", b" b='1'", b" p:b='1'", b" xml:lang='e'", b"<a>", b"</a>", b"<p:a>", b"</p:a>", b"<a/>", b"<b ", b"<!--", b"-->", b"--", b"-", b"<![CDATA[", b"]]>", b"]]", b"]", b"<?", b"?>", b"<?b ", b"?", b"!", b"<!DOCTYPE a>", b"\0", b"\x01", b"\xc3\xa9", b"\xff", b"\xef\xbf\xbf", b"\xf0\x9f\x98\x80", b"1", b".", b"#"]


def grown(chance, depth=0):
    """An element that is right."""
    name = chance.choice(["a", "b", "p:a", "q:b", "é"])
    more = dict((chance.choice(["b", "c", "p:b", "q:c", "xml:lang", "xmlns", "xmlns:p", "xmlns:q"]), chance.choice(["u", "v", "1", "a&#10;b\n&lt;", "x>'"])) for _ in range(chance.choice([0, 0, 1, 2, 4])))
    if depth == 0:
        more |= {"xmlns:p": "u", "xmlns:q": "v"}
    begin = f"<{name}" + "".join(f'{chance.choice([" ", "  ", chr(10)])}{n}={chr(34)}{v}{chr(34)}' for n, v in more.items())
    inside = "".join(chance.choice([lambda: grown(chance, depth + 1), lambda: "text ", lambda: "\r\n", lambda: "&#13;&gt;", lambda: "<![CDATA[<&]]>", lambda: "<!-- a - b -->", lambda: "<?c d?>", lambda: "é\U0001f600"])() for _ in range(chance.choice([0, 1, 2, 4]) if depth < 5 else 0))
    return begin + "/>" if not inside and chance.random() < 0.5 else begin + f">{inside}</{name}{chance.choice(['', ' '])}>"


def changed(chance, sound):
    data = chance.choice(sound) if chance.random() < 0.3 else grown(chance).encode()
    for _ in range(chance.choice([0, 1, 1, 2, 3])):
        at = chance.randrange(len(data) + 1)
        data = data[:at] + chance.choice(PIECES) + data[at + chance.choice([0, 0, 1, 2, 5]):]
    return data


def by_hand(program, folder):
    told = [(d, USUAL, w) for d, w in READ + MISREAD if w] + LIMITED
    lines = [run(program, folder, [(d if isinstance(d, bytes) else d.encode(), n, limits) for d, limits, _ in told]) for n in (1, 1000)]
    return len(told), [f"{d[:200]}: not {w}, but {str(line)[:600]}" for some in lines for (d, _, w), line in zip(told, some) if not (isinstance(line, list) and line[0] == w if isinstance(w, list) else isinstance(line, str) and w in line)]


def build(folder):
    program = os.path.join(folder, "wave")
    subprocess.run([WAVE, "build", "--sanitize", os.path.join(HERE, "document.wave"), "-o", program], check=True)
    if not shutil.which("go"):
        return program, None
    go = os.path.join(folder, "go")
    env = {**os.environ, "GOTOOLCHAIN": "local", "GOPROXY": "off", "GOFLAGS": "", "GOCACHE": os.path.join(ROOT, "target", "go"), "GOTELEMETRY": "off", "GOMAXPROCS": "2"}
    subprocess.run([shutil.which("go"), "build", "-p", "1", "-o", go, os.path.join(HERE, "document.go")], check=True, env=env, cwd=folder)
    return program, go


def main(args):
    files, seconds = [a for a in args if os.path.exists(a)], sum(float(a) for a in args if not os.path.exists(a))
    with tempfile.TemporaryDirectory(prefix="xml_") as folder:
        program, go = build(folder)
        if files:
            documents = [open(f, "rb").read() for f in files]
            taken, wrong = compare(program, go, folder, documents, [1000, 1 << 24, 1 << 28, 1 << 30])
            print(f"{len(files)} files, {taken} are taken, {len(wrong)} wrong", *wrong[:20], sep="\n")
            return bool(wrong)
        told, wrong = by_hand(program, folder)
        sound = [d.encode() for d, _ in READ]
        wrong += compare(program, go, folder, sound)[1]
        seed = random.randrange(10**9) if seconds else 0
        chance, count, taken, end = random.Random(seed), 0, 0, time.time() + seconds
        while not wrong and (count == 0 or time.time() < end):
            also, wrong = compare(program, go, folder, [changed(chance, sound) for _ in range(6000)])
            count, taken = count + 6000, taken + also
        # Without these the numbers above would say nothing.
        if not wrong and not count / 10 < taken < count * 0.9:
            wrong = [f"{taken} of {count} are taken"]
        print(f"{told} documents by hand, and {count} changed ones from seed {seed}: {taken} are taken. {len(wrong)} wrong" + ("" if go else "; there is no Go here, so nothing was compared with it"), *wrong[:20], sep="\n")
        return bool(wrong)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
