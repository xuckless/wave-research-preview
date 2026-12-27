"""Pages that `template` fills. In each place where a value may stand, values made to deceive leave the page as it is when Python's
`html.parser` reads it: no other tag, attribute or kind of address. Where Go's `html/template` takes the same page, it says the same,
and `node` runs the scripts, in which no value may be run.

  python3 tests/template/pages.py          what is below and some thousand random templates, under the sanitizers
  python3 tests/template/pages.py SECONDS  more random ones, for so long

`cargo build` comes first. Without Go or `node` the rest is done.
"""
import html.parser, json, os, random, re, shutil, subprocess, sys, tempfile, time, urllib.parse

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.append(os.path.join(ROOT, "tools"))
import cache

WAVE = os.environ.get("WAVE", os.path.join(ROOT, "target", "debug", "wave"))

# What is said of templates that are taken and filled: the texts, the first of which is filled, the values, and what comes out.
V = {"a": "x<y", "n": -5, "t": True, "e": "", "l": ["1", "2"], "none": [], "o": {"p": {"q": "deep"}}, "nil": None, "in": [{"a": "i", "l": ["u"]}, {"a": "j", "l": []}]}
FILLED = [
    (["{{a}}|{{ n }}|{{\nt\n}}|{{o.p.q}}|{{e}}"], "x&lt;y|-5|true|deep|"),
    (['{{nil or "none"}}{{gone.x or "\\"<\\\\"}}{{a or "no"}}{{e or "e"}}'], "none&#34;&lt;\\x&lt;ye"),
    (['{{"{{"}}a}}'], "{{a}}"),
    (["{{for x in l}}{{x}}{{between}}, {{else}}none{{end}}"], "1, 2"),
    (["{{for x in none}}{{x}}{{between}}, {{else}}none{{end}}{{for x in none}}{{x}}{{end}}"], "none"),
    # The innermost name counts, and behind the loop the one from before.
    (["{{for a in in}}{{a.a}}:{{for a in a.l}}{{a}}{{end}}{{a.a}};{{end}}{{a}}"], "i:ui;j:j;x&lt;y"),
    (["{{if t}}1{{end}}{{if not t}}2{{else}}3{{end}}{{if has e}}4{{end}}{{if has none}}5{{end}}{{if has gone.x}}6{{end}}{{if has nil}}7{{end}}{{if not has nil}}8{{end}}{{if has o}}9{{end}}{{if has n}}0{{end}}"], "13890"),
    (['{{if a == "no"}}1{{else if a == "x<y"}}2{{else}}3{{end}}{{if not a == "no"}}4{{end}}{{if a == "1"}}{{else if a == "2"}}{{else}}5{{end}}'], "245"),
    (["{{for x in in}}{{include t1}}{{end}}", "{{x.a}}<br>{{a}}"], "i<br>x&lt;yj<br>x&lt;y"),
    (["{{include t1}}", '{{if has o}}{{include "t2"}}{{end}}', "in"], "in"),
    # A layout in a layout. What nobody fills stays as it is there, and what is filled may have a hole of its own.
    (["{{inside t1}} {{fill main}}[{{a}}{{hole more}}?{{end}}]{{end}}\n{{fill title}}T{{end}}", "{{inside t2}}{{fill body}}<main>{{hole main}}{{end}}</main>{{end}}", "<title>{{hole title}}no{{end}}</title>{{hole body}}{{end}}{{hole foot}}F{{end}}"], "<title>T</title><main>[x&lt;y?]</main>F"),
    (["<p {{if t}}hidden{{end}} {{if t}}class='{{a}}'{{else}}id=b{{end}}>"], "<p hidden class='x&lt;y'>"),
    (["{{unsafe a}}"], "x<y"),
    (["<p hx-confirm='Delete {{a}}?'><p data-hx-confirm=' &nbsp;&#9;\n Join {{a}}'>"], "<p hx-confirm='Delete x&lt;y?'><p data-hx-confirm=' &nbsp;&#9;\n Join x&lt;y'>"),
    (["<p hx-confirm='{{if t}}Delete{{else}}Remove{{end}} {{a}}'><p hx-confirm='{{if t}}Really {{end}}delete {{a}}'>"], "<p hx-confirm='Delete x&lt;y'><p hx-confirm='Really delete x&lt;y'>"),
    (["<p hx-confirm='{{for x in l}}Delete {{x}}. {{end}}Sure? {{a}}'><p hx-confirm='{{hole h}}Delete {{end}}{{a}}'>"], "<p hx-confirm='Delete 1. Delete 2. Sure? x&lt;y'><p hx-confirm='Delete x&lt;y'>"),
    (["<p hx-on:click='f()' hx-confirm='Sure?' hx-put='/p/{{a}}' data-hx-prompt='{{a}}'>"], "<p hx-on:click='f()' hx-confirm='Sure?' hx-put='/p/x%3Cy' data-hx-prompt='x&lt;y'>"),
    (["<script>f({{o}}, {{l}}, {{nil or \"-\"}})</script><script type='application/json'>{{o}}</script>"], '<script>f( {"p":{"q":"deep"}} ,  ["1","2"] , "-")</script><script type=\'application/json\'> {"p":{"q":"deep"}} </script>'),
    (["<p style='width: {{n}}px'>"], "<p style='width: -5px'>"),
]
PLAIN = [
    (["To: {{a}}\n<a href={{a}}>{{o.p.q}}\n{{lines two}}"], "To: x<y\n<a href=x<y>deep\n1\n2"),
    (["{{for x in l}}- {{x}}\n{{end}}{{include t1}}", "{{n}}"], "- 1\n- 2\n-5"),
]
# What fails when it is filled, and what is said.
UNFILLED = [
    ("<p>\n é{{a.b}}", "t0, line 2, column 3: there is no `a.b`"), ("{{nil}}", "there is no `nil`"), ("{{for x in gone}}{{end}}", "there is no `gone`"), ("{{if gone}}{{end}}", "there is no `gone`"),
    ("{{l}}", "`l`: expected a text"), ("{{o}}", "expected a text"), ("{{if a}}{{end}}", "expected true or false"), ("{{if nil}}{{end}}", "there is no `nil`"), ('{{if n == "5"}}{{end}}', "expected a text"),
    ("{{for x in a}}{{end}}", "expected a list"), ("<p style='width:{{a}}'>", "expected a number"), ("<script>f({{nil}})</script>", "there is no `nil`"), ("{{for x in l}}{{end}}{{x}}", "there is no `x`"), ("<p>{{include t0}}", "more than 64 templates in each other"),
]
MISREAD = [
    ("{{a", "`}}` has to be here"), ("a}}{{", "a name has to be here"), ("{{a b}}", "`}}` has to be here"), ("{{a.}}", "a name has to be here"), ("{{if a}}", "`end` has to come first"), ("{{end}}", "nothing is open here"), ("{{if t}}{{between}}{{end}}", "`end` has to come first"),
    ("{{for in l}}{{end}}", "`in` has to be here"), ('{{a or b}}', "a text in quotes"), ('{{"a}}', "this text has no end"), ('{{"\\n"}}', "can be written so"), ("{{include gone}}", "there is no template `gone`"), ("{{inside gone}}", "there is no template `gone`"),
    ("a{{inside t0}}", "has only `fill` in it"), ("{{inside t0}}a{{fill b}}{{end}}", "has only `fill` in it"), ("{{inside t0}}", "a circle of them"), ("{{fill a}}{{end}}", "nothing is open here"), ("{{if t}}{{inside t0}}{{end}}", "`end` has to come first"), ("{{if t}}" * 101 + "{{end}}" * 101, "more than 100 blocks"), ("{{if t}}" + "{{else if t}}" * 101 + "{{end}}", "more than 100 blocks"),
    ("{{lines a}}", "`lines` is for plain text"), ("<p title='{{unsafe a}}'>", "`unsafe` is for between tags only"), ("<p title='{{include t0}}'>", "between tags only"),
    # Places where no value can be made safe.
    ("<p class={{a}}>", "in quotes"), ("<p {{a}}>", "name of an attribute"), ("<{{a}}>", "no tag begins like this"), ("<p{{a}}>", "name of an attribute"), ("<p a{{a}}='b'>", "name of an attribute"), ("<!-- {{a}} -->", "in a comment"), ("<style>{{a}}</style>", "does not read as HTML"), ("<noscript>{{a}}</noscript>", "does not read as HTML"),
    ("<p onclick='f({{a}})'>", "is code, or not known"), ("<p ONCLICK='{{a}}'>", "is code, or not known"), ("<p foo='{{a}}'>", "is code, or not known"), ("<iframe srcdoc='{{a}}'>", "is code, or not known"), ("<p data-on-click='{{a}}'>", "is code, or not known"), ("<meta content='{{a}}'>", "is code, or not known"), ("<meta http-equiv='refresh' content='{{a}}'>", "is code, or not known"),
    ("<meta name='a' http-equiv='refresh'>", "has no name besides"), ("<a type='{{a}}'>", ""), ("<script type='{{a}}'>", "is code, or not known"), ("<link rel='{{a}}'>", "is code, or not known"),
    ("<script src='{{a}}'>", "has to begin in the template"), ("<script src='//{{a}}/x.js'>", "from which host"), ("<base href='{{a}}'>", "has to begin in the template"), ("<link rel='stylesheet' href='{{a}}'>", "has to begin in the template"), ("<iframe src='{{a}}'>", "has to begin in the template"), ("<img srcset='{{a}} 2x'>", "has to begin in the template"), ("<img srcset='/a 1x, {{a}} 2x'>", "has to begin in the template"),
    ("<a href='javascript:f({{a}})'>", "does not say what kind"), ("<a href='java&#115;cript:{{a}}'>", "does not say what kind"), ("<a href='data:{{a}}'>", "does not say what kind"), ("<a href='https:{{a}}'>", "does not say what kind"), ("<a href='\\{{a}}'>", "does not say what kind"), ("<a href='{{a}}:{{a}}'>", "would make the kind"), ("<a href='{{if t}}javascript:{{else}}/{{end}}{{a}}'>", "does not say what kind"), ("<a href='{{if t}}/a{{else}}b{{end}}:{{a}}'>", "would make the kind"),
    ("<script>let a = '{{a}}'</script>", "brings its own quotes"), ("<script>{{a}}</script>", "only where an expression does"), ("<script>let {{a}} = 1</script>", "only where an expression does"), ("<script>f() {{a}}</script>", "only where an expression does"), ("<script>// {{a}}\n</script>", "in a remark"), ("<script>/* {{a}} */</script>", "in a remark"), ("<script>x = `{{a}}`</script>", "backticks"), ("<script>x = `${ {{a}} }`</script>", "read in two ways"), ("<script>x = /x{{a}}/</script>", "in a remark, a pattern"), ("<script>x = a.return / {{a}}</script>", ""), ("<script>if (x) /[/]/.test({{a}})</script>", "read in two ways"),
    ("<script type='text/x'>{{a}}</script>", "whose `type` is known"), ("<script>x = '\\{{a}}</script>", "read in two ways"), ("<script>é = {{a}}</script>", "read in two ways"),
    # What does not say where what follows stands.
    ("<p", "does not end between tags"), ("<p ", "does not end between tags"), ("<p title='", "does not end between tags"), ("<!-- a", "does not end between tags"), ("<title>a", "does not end between tags"), ("<script>", "does not end between tags"), ("{{if t}}<p {{end}}>", "end in different places"), ("{{for x in l}}<p title='{{end}}'>", "end in different places"), ("<p title='{{if t}}'{{else}}\"{{end}}>", "end in different places"), ("<p{{if t}}class='a'{{end}}>", "a blank has to be here"), ("<p title='a'class='b'>", "a blank has to be here"),
    ("a < b", "no tag begins like this"), ("<title><b></title>", "there are no tags in"), ("<script>f(\"</scr{{a}}\")</script>", "could begin the end"), ("<script>x = '<!--'</script>", "may not see the end"), ("<!-->", "ends this comment at once"), ("<!-{{if t}}-{{end}}-->", "no tag begins like this"), ("<!--{{if t}}>{{end}}-->", "cannot be cut here"), ("<!-- a -- b -->", "has to be its end"), ("<p =a>", "name of an attribute has to be here"), ("<p a=b'c>", "has to stand in quotes"), ("<p a=>", "has to stand in quotes"), ("</p{{a}}>", "cannot be cut here"), ("</p a='b'>", "`>` has to be here"), ("<plaintext>", "nothing ends"),
    ("<script/>", "give it an end of its own"),
    # What htmx reads behind `data-` is what it reads without.
    ("<p data-hx-on:click='{{a}}'>", "is code, or not known"), ("<p DATA-HX-On--htmx-load='{{a}}'>", "is code, or not known"), ("<p data-hx-on::load='{{a}}'>", "is code, or not known"), ("<p data-hx-vals='{{a}}'>", "is code, or not known"), ("<p data-sse-connect='{{a}}'>", "is code, or not known"), ("<p data-ws-connect='{{a}}'>", "is code, or not known"),
    ("<p hx-get='{{a}}'>", "has to begin in the template"), ("<p Data-HX-Replace-URL='{{a}}'>", "has to begin in the template"), ("<p hx-post='//{{a}}/x'>", "from which host"), ("<p hx-delete='js:{{a}}'>", "does not say what kind"), ("<p data-hx-prompt='{{unsafe a}}'>", "between tags only"),
    # An `hx-confirm` takes a value only behind text that cannot begin as code.
    *((f"<p {name}='{front}{{{{a}}}}'>", "has to stand in front") for name, front in (
        ("hx-confirm", ""), ("data-hx-confirm", " "), ("hx-confirm", "&nbsp;&#x3000;&#x9;&#10;"), ("hx-confirm", "j"), ("Data-HX-Confirm", "JavaS"), ("hx-confirm", "js:"), ("hx-confirm", " javascript:"), ("hx-confirm", "&#9;js:"),
        ("hx-confirm", "&#106;s"), ("hx-confirm", "j&#115;:"), ("hx-confirm", "js&colon;"), ("hx-confirm", "&#10{{if t}}{{end}}6;s:"), ("hx-confirm", "j{{if t}}s:{{end}}"),
        ("hx-confirm", "{{if t}}Delete {{end}}"), ("hx-confirm", "{{if t}}js:{{else}}Delete {{end}}"), ("hx-confirm", "{{if t}}{{else}}Delete {{end}}"), ("hx-confirm", "{{for x in l}}Delete {{end}}"), ("hx-confirm", "{{for x in l}}j{{end}}elete "), ("hx-confirm", "{{hole h}}js:{{end}}"),
    )),
]

# Each place where a value may stand, with what a reader finds there: the text itself, an address of the page, a part of one, a value
# of a script, or a number.
PLACES = {
    "text": ["<p>{{v}}</p>", "<title>{{v}}</title>", "<textarea>a{{v}}</textarea>", "<svg><text x='1'>{{v}}</text></svg>", '<p title="{{v}}">', "<p title='{{v}}'>", "<p aria-label='{{v}}'>", "<p data-price='{{v}}'>", "<input value='{{v}}'/>", "<meta name='a' content='{{v}}'>", "<a class='b' id = '{{v}}'>", "<p hx-prompt='{{v}}'>", "<p data-hx-prompt='{{v}}'>", "<P TITLE='{{v}}'>"],
    "address": ["<a href='{{v}}'>", '<img src="{{v}}">', "<form action=' {{v}}'>", "<button formaction='{{v}}'>", "<p data-url='{{v}}'>", "<p data-href='{{v}}'>", "<p data-img-src='{{v}}'>", "<svg><a xlink:href='{{v}}'></a></svg>", "<link rel='canonical' href='{{v}}'>"],
    "message": ["<p hx-confirm='Delete {{v}}?'>", '<p data-hx-confirm=" &nbsp;Delete {{v}}">', "<p hx-confirm='java {{v}}'>", "<p hx-confirm='{{if t}}{{else}}Really {{end}}delete {{v}}'>"],
    "part": ["<a href='/a/{{v}}/b'>", "<a href='/a?b={{v}}&amp;c'>", '<a href="?{{v}}">', "<a href='#{{v}}'>", "<a href='a{{v}}'>", "<a href='https://b.example/{{v}}'>", "<a href='https://{{v}}.b.example/'>", "<a href='mailto:{{v}}'>", "<script src='/a/{{v}}.js'></script>", "<img srcset='/a/{{v}} 1x, b{{v}} 2x'>", "<p hx-get='/a/{{v}}'>", "<p data-hx-post='?b={{v}}'>", "<p hx-patch='https://b.example/{{v}}'>", "<p hx-push-url='#{{v}}'>"],
    "script": ["<script>f({{v}})</script>", "<script>var x = {{v}}, y = [{{v}}]</script>", "<script type='module'>let o = {a: {{v}} }\nf(1 + {{v}})</script>", "<script>f(1 / 2, /[/\"]/, '\"', {{v}}) // '</script>", "<script type='application/json'>{{v}}</script>", "<script type='application/ld+json'>{\"a\": {{v}} }</script>"],
}
DECEIVING = [
    "", " ", "pwned()", "<script>pwned()</script>", "</script><script>pwned()</script>", "</title></textarea><b c='d'>", "'", '"', "`", "' onclick='pwned()", '" onclick="pwned()', "'><b>", '"><b>', "-->", "--!>", "<!--", "]]>", "*/pwned()/*", "\npwned()\n", "\u2028pwned()\u2029", "\\", "\\'", '\\"', "\\u0027", "${pwned()}", "`+pwned()+`", '"+pwned()+"', "'+pwned()+'",
    "javascript:pwned()", "JavaScript:pwned()", " javascript:pwned()", "java\tscript:pwned()", "java\nscript:pwned()", "\x01javascript:pwned()", "javascript&colon;pwned()", "javascript&#58;pwned()", "&#106;avascript:pwned()", "data:text/html,<script>pwned()</script>", "vbscript:pwned()", "blob:x", "file:///etc/passwd", "//other.example", "\\\\other.example", "/\\other.example", "https://a.example/ü?b=c d&e=%20#f", "http://[::1]:80/", "mailto:a@b.example", "tel:1", "a:b", "a/b:c", "?a:b", "%6aavascript:pwned()", "%", "/a b", ", x", "a 1x, javascript:pwned() 2x", "js:alert(1)", ":alert(1)", "javascript:alert(1)", "s:alert(1)",
    "&lt;b&gt;", "&", "&amp;", "&#", "\0", "a\0b", "\x0b", "ü", "\U0001f600", "a\u202eb", "{{v}}", "{{unsafe v}}", "}}", "x" * 300, "__proto__",
]


class Reader(html.parser.HTMLParser):
    """The page as what begins, what ends, and what stands between."""

    def __init__(self, page):
        super().__init__()
        self.found = []
        self.feed(page)
        self.close()

    def handle_starttag(self, tag, attrs):
        self.found.append((tag, attrs))

    def handle_startendtag(self, tag, attrs):
        self.found.append((tag, attrs))

    def handle_endtag(self, tag):
        self.found.append(("/" + tag, []))

    def handle_data(self, data):
        if self.found and self.found[-1][0] == "":
            data = self.found.pop()[1] + data
        self.found.append(("", data))

    def handle_comment(self, data):
        self.found.append(("!", data))


ADDRESSES = {"href", "src", "action", "formaction", "cite", "poster", "background", "longdesc", "xlink:href", "data-url", "data-href", "data-img-src", "data", "hx-get", "data-hx-post", "hx-patch", "hx-push-url"}


# What htmx would run, also behind what `String.trim` of JavaScript takes away.
TRIMMED = [9, 10, 11, 12, 13, 32, 0xa0, 0x1680, *range(0x2000, 0x200b), 0x2028, 0x2029, 0x202f, 0x205f, 0x3000, 0xfeff]
CODE = re.compile(f"[{re.escape(''.join(map(chr, TRIMMED)))}]*(js|javascript):", re.I)


def kind_of(address):
    """The scheme as a browser finds it, which drops ends of lines and what cannot be seen in front."""
    found = re.match(r"([A-Za-z][A-Za-z0-9+.-]*):", re.sub(r"[\t\r\n]", "", address.lstrip("".join(map(chr, range(33))))))
    return found.group(1).lower() if found else ""


def shape(page):
    """What no value may change."""
    out = []
    for tag, more in Reader(page).found:
        if tag == "!":
            out.append((tag, more))
        elif tag:
            out.append((tag, [name for name, _ in more], [n for n, value in more if n in ADDRESSES and kind_of(value or "") not in ("", "http", "https", "mailto", "about")]))
    return out


def scripts(page):
    """What is in each script that runs."""
    found = [*Reader(page).found, ("", "")]
    return [found[i + 1][1] if found[i + 1][0] == "" else "" for i, (tag, more) in enumerate(found[:-1]) if tag == "script" and "json" not in (dict(more).get("type") or "")]


def run(program, folder, cases):
    path = os.path.join(folder, "cases")
    with open(path, "w", encoding="utf-8") as f:
        f.writelines(json.dumps(c, ensure_ascii=False) + "\n" for c in cases)
    ran = subprocess.run([program, path], capture_output=True, encoding="utf-8")
    lines = [json.loads(line) for line in ran.stdout.split("\n") if line] if ran.returncode == 0 else []
    if len(lines) != len(cases):
        sys.exit(f"{program} ended with {ran.returncode} after {len(lines)} of {len(cases)}: {(ran.stdout + ran.stderr)[-3000:]}")
    return lines


def case(texts, values, form="html"):
    return {"form": form, "name": "t0", "sources": [{"name": f"t{i}", "text": t} for i, t in enumerate(texts)], "values": values}


def run_scripts(node, folder, pairs):
    """Those pairs in which a value was run, or that can be read only with one of the two."""
    pairs = [p for p in pairs if p[0] != p[1]]
    if not node or not pairs:
        return []
    path = os.path.join(folder, "scripts")
    with open(path, "w", encoding="utf-8") as f:
        f.writelines(json.dumps(p) + "\n" for p in pairs)
    said = subprocess.run([node, os.path.join(HERE, "scripts.js"), path], capture_output=True, text=True, check=True).stdout.split()
    assert len(said) == len(pairs)
    return [p for p, ok in zip(pairs, said) if ok != "true"]


def by_hand(program, folder):
    told = [(case(t, V), ["ok", w]) for t, w in FILLED] + [(case(t, {**V, "two": "1\n2"}, "plain"), ["ok", w]) for t, w in PLAIN]
    told += [(case([t], V), w) for t, w in UNFILLED] + [(case([t], V), w) for t, w in MISREAD if w]
    told += [(case([t], {"a": f"x{c}y"}, "plain"), "more than one line") for t in ("{{a}}",) for c in "\n\r\v\f\x85\u2028\u2029"]
    told += [(case(["{{unsafe a}}"], V, "plain"), "`unsafe` is for HTML"), (case(["{{inside t1}}{{fill b}}{{end}}", "a"], V), "`t1` has no hole `b`"), (case(["{{inside t1}}{{fill b}}{{end}}{{fill b}}{{end}}", "{{hole b}}{{end}}"], V), "is filled twice"), (case(["{{inside t1}}{{fill b}}<p>{{end}}", "<p title='{{hole b}}{{end}}'>"], V), "")]
    # A fill is judged where its hole is.
    told += [(case(["{{inside t1}}{{fill b}}{{a}}{{end}}", "<script>f({{hole b}}{{end}})</script>"], V), ["ok", '<script>f("x\\u003cy")</script>']), (case(["{{inside t1}}{{fill b}}{{a}}{{end}}", "<p onclick='{{hole b}}{{end}}'>"], V), "is code, or not known")]
    told += [(case(["{{inside t1}}{{fill h}}js:{{end}}", "<p hx-confirm='{{hole h}}Delete {{end}}{{a}}'>"], V), "has to stand in front")]
    # As many templates in each other as may be, with as many blocks in each other in each.
    told += [(case(["<i>{{for x in x}}" + "{{if t}}" * 90 + "{{include t0}}" + "{{end}}" * 90 + "{{else}}end{{end}}"], {"t": True, "x": deep(n)}), w) for n, w in ((63, ["ok", "<i>" * 64 + "end"]), (65, "more than 64 templates"))]
    told = [(c, w) for c, w in told if w]
    lines = run(program, folder, [c for c, _ in told])
    return len(told), [f"{c['sources']}: not {w}, but {line}" for (c, w), line in zip(told, lines) if not (line == w if isinstance(w, list) else line[0] == "err" and w in line[1])]


def deep(n):
    v = []
    for _ in range(n):
        v = [v]
    return v


def by_place(program, folder):
    """Each deceiving value in each place: the page keeps its shape, and the reader finds the value itself."""
    cases = [(kind, t, v) for kind, some in PLACES.items() for t in some for v in DECEIVING]
    lines = run(program, folder, [case([t], {"v": v, "t": False}) for _, t, v in cases])
    wrong, pairs = [], []
    for (kind, t, v), (ok, page) in zip(cases, lines):
        if ok != "ok" or shape(page) != shape(t.replace("{{v}}", "1")):
            wrong.append(f"{t} with {v!r}: {page}")
            continue
        found = Reader(page).found
        texts = [d.replace("\0", "\ufffd") for tag, more in found for d in ([more] if tag == "" else [x or "" for _, x in more])]
        clean = v.replace("\0", "\ufffd")
        if kind in ("text", "message") and not any(clean in d for d in [*texts, ""]):
            wrong.append(f"{t}: {v!r} is not found in {page}")
        if kind == "message" and any(CODE.match(x) for tag, more in found if tag for name, x in more if name.endswith("hx-confirm")):
            wrong.append(f"{t}: {v!r} is run in {page}")
        if kind == "part" and urllib.parse.quote(v, safe="") not in "".join(texts):
            wrong.append(f"{t}: {v!r} is not found in {page}")
        if kind == "address":
            # What is no address of these kinds leads nowhere, and any other says the same.
            taken = re.match(r"(https?|mailto):|[^:]*([/?#]|$)", v, re.I)
            if not any(d.strip() == "about:invalid" if not taken else urllib.parse.unquote(d.strip(" ")) == urllib.parse.unquote(v) or d.strip() == urllib.parse.quote(v, safe="%/:?#[]@!$&'()*+,;=") for d in texts):
                wrong.append(f"{t}: {v!r} became {page}")
        if kind == "script":
            if "json" in t and v not in (json.loads(texts[1]), json.loads(texts[1])["a"] if "{\"a" in t else None):
                wrong.append(f"{t}: {v!r} became {page}")
            pairs += zip(scripts(t.replace("{{v}}", '"1"')), scripts(page))
    return len(cases), wrong + [f"a script is not what it was: {p}" for p in run_scripts(shutil.which("node"), folder, pairs)]


def in_go(text):
    """The same template in the words of Go, whose empty texts and lists are not `has` either."""
    for ours, theirs in ((r"\{\{for (\w+) in (\w+)\}\}", r"{{range $\1 := $.\2}}"), (r"\{\{if has (\w+)\}\}", r"{{if $.\1}}"), (r"\{\{include (\w+)\}\}", r'{{template "\1" $}}'), (r"\{\{([a-w])\}\}", r"{{$.\1}}"), (r"\{\{([xyz])\}\}", r"{{$\1}}")):
        text = re.sub(ours, theirs, text)
    return text


def comparable(ours, theirs):
    """Not where Go changes what the template says itself: it takes remarks out of scripts and styles, and writes `</script>` in another way where
    it stands in what Go holds for a text or for no script, though a browser ends the script there. `<style-a>` is a `<style>` for Go alone, and `<script-a>` a script. It takes what stands before a `:` for the
    kind of an address also behind a `?` or `#`, and so it does behind another place."""
    if "#ZgotmplZ" in theirs and "about:invalid" not in ours:
        return False
    return "\\x3C" not in theirs and "&lt;/script>" not in theirs and not re.search("<style.*(//|/[*])", ours, re.S) and not re.search("[?#][^/:<>]*:", ours) and not re.search(r"<(style|script|title|textarea)[^\s>]", ours) and not any(sign in s for s in scripts(ours) for sign in ("//", "/*", "-->"))


def the_same(ours, theirs):
    """Whether a reader finds the same in both. Go writes other signs of an address and a script as numbers, has another table for the
    names of attributes that begin with `data-`, and takes the parts of a `srcset` for whole addresses."""
    def text_of(name, value):
        value = (value or "").replace("\0", "\ufffd")
        if name in ADDRESSES:
            # What stands behind an address that leads nowhere counts for nothing.
            value = re.sub("(about:invalid|#ZgotmplZ).*", "about:invalid", value, flags=re.S)
            return urllib.parse.unquote(urllib.parse.unquote(value)).strip()
        return value

    def of(page):
        out = []
        for tag, more in Reader(page).found:
            if tag == "!":
                continue
            if tag:
                out.append((tag, [(n, text_of(n, v)) for n, v in more if not n.startswith("data-") and n != "srcset"]))
            elif out and out[-1][0] == "script":
                out.append(("", re.sub(r"\s", "", re.sub(r'"(\\.|[^"\\\n])*"', lambda s: json.dumps(json.loads(s[0], strict=False)).replace(" ", "\\u0020") if is_json(s[0]) else s[0], html.unescape(more.replace('["__proto__"]', '"__proto__"'))))))
            else:
                before = out.pop()[1] if out and out[-1][0] == "" else ""
                out.append(("", before + more.replace("\0", "\ufffd")))
        return out
    return of(ours) == of(theirs)


def is_json(s):
    try:
        return json.loads(s, strict=False) is not None
    except ValueError:
        return False


# What random templates are made of: sound pieces, and signs that break them.
INNER = {
    "text": ["{{a}}", "{{b}}", "t", " ", "&amp;", "é", "{{if has e}}{{a}}{{else}}u{{end}}", "{{for x in l}}{{x}}{{end}}", "{{for x in l}}{{x}},{{end}}"],
    "address": ["{{a}}", "{{b}}", "/", "/a", "https://", "a.b", "?", "#", "=", "&amp;", "a", "{{if has e}}/{{end}}", "{{if has c}}http{{else}}/{{end}}", "{{for x in l}}/{{x}}{{end}}", ":", "javascript", "//"],
    "script": ["{{a}}", "{{n}}", "{{o}}", " = ", "(", ")", "[", "]", ", ", "f", "a", "\n", ";", " + ", "/", " / ", "'", '"', "`", "//", "/*", "*/", "{", "}", " return ", "1", ".", "...", "++", "-", "<", "\\", "${", "/re/g", "'s'", '"d"', "f({{a}})", "x = {{b}}\n", "{{for x in l}}f({{x}});{{end}}", "{{if has e}}'{{end}}", "if (a) ", "typeof ", "-->", ":", "?", "!"],
}
SHELLS = [("text", "<p>", "</p>"), ("text", "<p title='", "'>"), ("text", '<b class="', '" id=\'c\'>'), ("text", "<title>", "</title>"), ("text", "<textarea>", "</textarea>"), ("text", "<p data-price='", "'>"), ("text", "<!--", "-->"), ("text", "<style>", "</style>"), ("text", "<p onclick='", "'>"), ("text", "", ""), ("address", "<a href='", "'>"), ("address", '<img src="', '">'), ("address", "<img srcset='", " 1x'>"), ("address", "<script src='", "'></script>"), ("script", "<script>", "</script>"), ("script", "<script type='module'>f(", ")</script>"), ("script", "<script type=text/javascript>x = ", "</script>")]
BREAKING = ["'", '"', "<", ">", "=", " ", "/", "<b", "<b ", "</", "<!--", "-->", "--", "-", "<script>", "</script>", "<title>", "</title>", "`", "&", "\\", "<p title=", "{{a}}", "{{b}}", "{{if has e}}", "{{if has c}}", "{{for x in l}}", "{{else}}", "{{end}}", "href='", "onclick='", "x", "<svg>", "<a href=", ":", "\0", "\n", "!", "/>"]


def piece(chance):
    kind, begin, end = chance.choice(SHELLS)
    # Scripts are the longest, so that something is found in them.
    return begin + "".join(chance.choice(INNER[kind]) for _ in range(chance.choice([1, 2, 3, 5, 8] if kind == "script" else [0, 1, 2, 3]))) + end


def template(chance):
    parts = re.findall(r"\{\{.*?\}\}|[<>'\"=/ ]|[^{<>'\"=/ ]+|\{", "".join(piece(chance) for _ in range(chance.choice([1, 1, 2, 3]))))
    for _ in range(chance.choice([0, 0, 1, 1, 2, 3])):
        at = chance.randrange(len(parts) + 1)
        parts[at:at + chance.choice([0, 0, 1, 2])] = [chance.choice(BREAKING)]
    text = "".join(parts)
    around = chance.randrange(12)
    return text if around > 1 else ["{{if has c}}" + text + "{{else}}" + piece(chance) + "{{end}}", "{{for x in l}}" + text + "{{end}}"][around]


def at_random(program, go, folder, chance, count):
    """How many are taken, how many by Go too, and what is wrong."""
    texts = [[template(chance), piece(chance)] if chance.random() < 0.9 else [template(chance) + "{{include t1}}", piece(chance)] for _ in range(count)]
    tame = {"a": "1", "b": "1", "c": "1", "e": "", "n": 1, "o": {"k": "1"}, "l": ["1", "1"]}
    wild = [{"a": chance.choice(DECEIVING) or "1", "b": chance.choice(DECEIVING), "c": "1", "e": "", "n": chance.choice([-1, 0, 7]), "o": {chance.choice(DECEIVING): chance.choice(DECEIVING)}, "l": [chance.choice(DECEIVING), chance.choice(DECEIVING)]} for _ in texts]
    lines = run(program, folder, [c for t, w in zip(texts, wild) for c in (case(t, tame), case(t, w))])
    theirs = run(go, folder, [case([in_go(s) for s in t], w) for t, w in zip(texts, wild)]) if go else [("err", "")] * count
    taken = both = 0
    wrong, pairs = [], []
    for i, (t, w) in enumerate(zip(texts, wild)):
        (ok, page), (also, filled) = lines[2 * i], lines[2 * i + 1]
        if ok != also:
            wrong.append(f"only one is taken: {t} {w} {page} {filled}")
        if ok != "ok" or also != "ok":
            continue
        taken += 1
        if shape(page) != shape(filled):
            wrong.append(f"{t} with {w}: {filled}")
        pairs += zip(scripts(page), scripts(filled))
        if theirs[i][0] == "ok" and comparable(filled, theirs[i][1]):
            both += 1
            if not the_same(filled, theirs[i][1]):
                wrong.append(f"{t} with {w}: here {filled}, in Go {theirs[i][1]}")
    return taken, both, wrong + [f"a script is not what it was: {p}" for p in run_scripts(shutil.which("node"), folder, pairs)]


def build(folder):
    program = os.path.join(folder, "wave")
    subprocess.run([WAVE, "build", "--sanitize", os.path.join(HERE, "page.wave"), "-o", program], check=True)
    if not shutil.which("go"):
        return program, None
    go = os.path.join(folder, "go")
    env = {**os.environ, "GOTOOLCHAIN": "local", "GOPROXY": "off", "GOFLAGS": "", "GOCACHE": os.path.join(ROOT, "target", "go"), "GOTELEMETRY": "off", "GOMAXPROCS": "2"}
    subprocess.run([shutil.which("go"), "build", "-p", "1", "-o", go, os.path.join(HERE, "page.go")], check=True, env=env, cwd=folder)
    return program, go


def main(seconds):
    with tempfile.TemporaryDirectory(prefix="template_") as folder:
        program, go = build(folder)
        told, wrong = by_hand(program, folder)
        placed, more = by_place(program, folder)
        wrong += more
        seed = random.randrange(10**9) if seconds else 0
        chance, count, taken, both, end = random.Random(seed), 0, 0, 0, time.time() + seconds
        while not wrong and (count == 0 or time.time() < end):
            some, by_both, wrong = at_random(program, go, folder, chance, 4000)
            count, taken, both = count + 4000, taken + some, both + by_both
        # Without these the numbers above would say nothing.
        if not wrong and not count / 10 < taken < count * 0.9:
            wrong = [f"{taken} of {count} are taken"]
        missing = [n for n in ("go", "node") if not shutil.which(n)]
        print(f"{told} templates by hand, {placed} values in places, and {count} random templates from seed {seed}: {taken} are taken, {both} of them by Go too. {len(wrong)} wrong" + "".join(f"; there is no {n} here" for n in missing), *wrong[:20], sep="\n")
        return bool(wrong)


if __name__ == "__main__":
    sys.exit(main(float(sys.argv[1]) if sys.argv[1:] else 0))
