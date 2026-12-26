//! What a package promises, and what is told when that changes.

use super::fetched::{World, holds};

const KIT: &str = r#"

pub type wrong = enum {
    low,
    high(i64),
} derives eq

pub type pair = struct {
    pub left: i64,
    pub right: i64,
}

pub type hidden = struct {
    inside: i64,
}

pub type tally = struct {
    pub name: i64,
    seen: i64,
    more: i64,
}
    invariant seen >= more

pub fn add(t: mut tally, n: i64) needs {}
    changes t.seen
{
    t.seen = max(n, t.more)
}

pub type spot = extern struct {
    x: i32,
    y: i32,
}

pub interface sized {
    fn size(self: self) -> i64 needs {}
}

impl sized for pair {
    fn size(self: pair) -> i64 needs {} {
        return self.left + self.right
    }
}

pub const most: i64 = 10

fn fair(n: i64) -> bool needs {} {
    return deeper(n)
}

fn deeper(n: i64) -> bool needs {} {
    return n >= 0
}

pub fn half(n: i64) -> i64 fails wrong needs { alloc }
    requires fair(n)
    ensures result <= n
    example (catch half(4)) == ok(2)
{
    if n > 10 { fail high(n) }
    return n / 2
}

pub fn plain(p: pair) -> i64 needs {} {
    // It says so little.
    return p.left
}

fn own(n: i64) -> i64 needs {} {
    return n
}
"#;

/// A change of the text, and what `check` says of it: how far it goes, where, and what.
const CHANGES: &[(&str, &str, &[&str])] = &[
    // Nothing that anybody was promised.
    ("return p.left", "return p.left + 0", &[]),
    ("return n\n", "return n + 0\n", &[]),
    ("    // It says so little.\n", "    // It says less.\n\n", &[]),
    ("requires fair(n)", "requires  fair( n )", &[]),
    ("inside: i64", "inside: i64,\n    more: bool", &[]),
    ("fn own(n: i64)", "fn own(m: i64, n: i64)", &[]),
    ("invariant seen >= more", "invariant seen >= more - 1", &[]),
    ("    seen: i64,\n    more: i64,\n}\n    invariant seen >= more\n", "    seen: i64,\n}\n", &[]),
    ("changes t.seen", "changes t.seen, t.more", &[]),
    // More than before.
    ("pub fn plain(p: pair) -> i64 needs {} {", "pub fn plain(p: pair) -> i64 needs {}\n    ensures result == p.left\n{", &["strengthened kit.plain ensures `result == p.left` is new"]),
    ("pub fn plain(p: pair) -> i64 needs {} {", "pub fn plain(p: pair) -> i64 needs {}\n    example plain(pair(left: 1, right: 2)) == 1\n{", &["strengthened kit.plain example `plain(pair(left: 1, right: 2)) == 1` is new"]),
    ("needs { alloc }", "needs {}", &["strengthened kit.half needs `alloc` no longer"]),
    ("fn own(", "pub fn own(", &["strengthened kit.own is new"]),
    // Less, or something that others have to follow.
    ("pub fn plain(", "fn plain(", &["weakened kit.plain is gone, or no longer public"]),
    ("    ensures result <= n\n", "", &["weakened kit.half ensures `result <= n` no longer"]),
    ("    example (catch half(4)) == ok(2)\n", "", &["weakened kit.half example `(catch half(4)) == ok(2)` no longer"]),
    ("    ensures result <= n\n", "    requires n < 1000\n    ensures result <= n\n", &["weakened kit.half requires `n < 1000` is new"]),
    ("pub fn plain(p: pair) -> i64 needs {} {", "pub fn plain(p: pair) -> i64 needs { alloc } {", &["weakened kit.plain needs `alloc` is new"]),
    ("plain(p: pair) -> i64", "plain(p: pair, n: i64) -> i64", &["weakened kit.plain `fn(p: kit.pair, n: i64) -> i64`, and before `fn(p: kit.pair) -> i64`"]),
    ("plain(p: pair) -> i64 needs {} {\n    // It says so little.\n    return p", "plain(q: pair) -> i64 needs {} {\n    return q", &["weakened kit.plain `fn(q: kit.pair)"]),
    ("    low,\n", "    low,\n    odd,\n", &["weakened kit.wrong `variant odd()` is new"]),
    ("    pub right: i64,\n", "    pub right: i64,\n    more: bool,\n", &["weakened kit.pair `plain owned type with private fields`"]),
    ("    x: i32,\n    y: i32,\n", "    y: i32,\n    x: i32,\n", &["weakened kit.spot has the same parts in another order"]),
    ("fn size(self: self) -> i64 needs {}\n", "fn size(self: self) -> i64 needs { alloc }\n", &["weakened kit.sized `fn size("]),
    // Nothing public changed, and yet nobody may take one into an isolate any more.
    ("inside: i64", "inside: blob", &["weakened kit.hidden stays `out of isolates` is new"]),
    // Only a person can tell.
    ("changes t.seen", "changes t.seen, t.name", &["unknown kit.add ensures `changes something private of t, t.name`, and before `changes something private of t`"]),
    ("ensures result <= n", "ensures result < n + 1", &["unknown kit.half ensures `result < n + 1`, and before `result <= n`"]),
    ("return n >= 0", "return n > -1", &["unknown kit.half requires `fair(n)` calls something that was changed"]),
    ("i64 = 10", "i64 = 11", &["unknown kit.most value `11`, and before `10`"]),
];

#[test]
fn a_change_of_a_promise_is_told() {
    let world = World::new("promised");
    world.write("kit/wave.toml", &world.settings("kit", "1.0.0", "\"alloc\"", &[]));
    world.write("kit/kit.wave", KIT);
    holds(&world.wave("kit", &["accept"]), true, &["`spec.lock` has what"]);
    let lock = world.read("kit/spec.lock");
    let mut wrong = Vec::new();
    for (from, to, says) in CHANGES {
        assert_eq!(KIT.matches(from).count(), 1, "{from}");
        world.write("kit/kit.wave", &KIT.replace(from, to));
        let (_, got) = world.wave("kit", &["check"]);
        let told: Vec<&str> = got.lines().filter_map(|l| l.strip_prefix("spec.lock: ")).collect();
        if told.len() != says.len() || !told.iter().zip(*says).all(|(got, want)| got.starts_with(want)) {
            wrong.push(format!("{from:?} -> {to:?}: {got}"));
        }
        // It tells, and refuses nothing.
        if !says.is_empty() && got.contains(": E") {
            wrong.push(format!("{to:?} is no program: {got}"));
        }
    }
    super::report(wrong);
    // What is accepted is no difference any more, and the file has one form.
    holds(&world.wave("kit", &["accept"]), true, &["unknown       kit.most value `11`"]);
    assert_ne!(world.read("kit/spec.lock"), lock);
    assert!(!world.wave("kit", &["check"]).1.contains("spec.lock"));
    world.write("kit/kit.wave", KIT);
    let json = world.wave("kit", &["check", "--json"]).1;
    assert!(json.lines().next().unwrap().contains("\"code\": \"unknown\", \"phase\": \"contract\", \"def\": \"kit.most\"") , "{json}");
    world.write("kit/spec.lock", "anything");
    holds(&world.wave("kit", &["check"]), false, &["`spec.lock` was changed by hand"]);
}
