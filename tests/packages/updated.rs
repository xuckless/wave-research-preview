//! `wave update`, `outdated` and `publish`, and what they notice of a change.

use super::fetched::{World, holds};
use super::*;

/// How a change that endangers a program shows in the report.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Shown {
    /// The program does not check, or one of its tests fails.
    Error,
    /// Something that was promised is different.
    Promise,
    /// Only that the code of something it uses changed.
    Code,
}

/// Ten changes of the package in `jq/values`, each of which breaks or endangers the program in `jq/app`: what it does to the
/// program, the texts that change, how it shows, and what the report says. SPEC.md has the count.
const TEN: &[(&str, &[(&str, &str)], Shown, &[&str])] = &[
    ("an error has a second variant", &[("misread(i64, i64, string) }", "misread(i64, i64, string), too_deep }")], Shown::Error,
        &["weakened      `variant too_deep()` is new", "E0111 this match does not cover `too_deep` (in `main`)"]),
    ("a function has another name", &[("float_of(", "to_float(")], Shown::Error,
        &["values.float_of\n    weakened      is gone", "E0101 "]),
    ("it prints, which nobody expects of it", &[("import math\n", "import math\nimport term\n"), ("opposite(n: str) -> string needs { alloc }", "opposite(n: str) -> string needs { alloc, io.term }"), ("    if is_negative(n) { copy n[1..", "    term.print(\"here\")\n    if is_negative(n) { copy n[1.."), ("    example opposite(\"-1.50\") == \"1.50\"\n    example opposite(\"2\") == \"-2\"\n", ""), ("needs = [\"alloc\"]", "needs = [\"alloc\", \"io.term\"]")], Shown::Error,
        &["effects   io.term is new, and above the ceiling", "values.opposite\n    weakened      needs `io.term` is new"]),
    ("what it takes is less", &[("by_name(members: slice[member]) -> vec[i64] needs { alloc }\n", "by_name(members: slice[member]) -> vec[i64] needs { alloc }\n    requires len(members) > 0\n")], Shown::Error,
        &["values.by_name\n    weakened      requires `len(members) > 0` is new"]),
    ("a limit is higher than the stack allows", &[("deepest: i64 = 1000", "deepest: i64 = 100000")], Shown::Error,
        &["values.deepest\n    unknown       value `100000`, and before `1000`"]),
    ("0 is no longer true", &[("null | truth(false) => false,", "null | truth(false) => false,\n        number(n) => float_of(n) != 0.0,")], Shown::Code,
        &["the code of values.is_true changed"]),
    ("the members of an object come in another order", &[("for m in members { yield m.value }", "for i in by_name(members) { yield members[i].value }")], Shown::Code,
        &["the code of values.elements changed"]),
    ("columns in messages begin with 0", &[("    var col = 1\n", "    var col = 0\n")], Shown::Error,
        &["E0613 "]),
    ("sorting takes the square of the time", &[("    sort_by(mut out, fn(i: i64, j: i64) { order_text(members[i].name, members[j].name) < 0 })\n", "    for i in 0..len(out) {\n        for j in 0..len(out) - 1 {\n            if order_text(members[out[j]].name, members[out[j + 1]].name) > 0 { swap(mut out, j, j + 1) }\n        }\n    }\n")], Shown::Code,
        &["the code of values.by_name"]),
    ("a result that is no number ends the program", &[("pub fn computed(x: f64) -> json needs { alloc } {\n", "pub fn computed(x: f64) -> json needs { alloc } {\n    assert x == x\n")], Shown::Code,
        &["the code of values.computed changed"]),
];

fn jq(name: &str) -> World {
    let world = World::new(name);
    for folder in ["values", "app"] {
        copy_all(&here("jq").join(folder), &world.0.join(folder));
    }
    let settings = world.read("app/wave.toml").replace("path = \"../values\"", &format!("git = \"{}\", version = \"1.0\"", world.address("values")));
    world.write("app/wave.toml", &settings);
    world.tag("values", "1.0.0");
    holds(&world.wave("app", &["update", "--accept"]), true, &[]);
    world
}

#[test]
fn an_update_names_what_endangers_the_program() {
    let rows: Vec<usize> = (0..TEN.len()).collect();
    all_of(&rows, |i| {
        let (what, edits, shown, says) = &TEN[*i];
        let world = jq(&format!("ten{i}"));
        for (from, to) in *edits {
            let file = if from.starts_with("needs = ") { "values/wave.toml" } else { "values/values.wave" };
            assert!(world.read(file).contains(from), "{from}");
            world.write(file, &world.read(file).replace(from, to));
        }
        world.write("values/wave.toml", &world.read("values/wave.toml").replace("1.0.0", "1.1.0"));
        world.tag("values", "1.1.0");
        let before = (world.read("app/wave.toml"), world.read("app/wave.lock"));
        let (ok, got) = world.wave("app", &["update", "values"]);
        let found = if got.contains("does not check with it") { Shown::Error } else if ["weakened", "unknown", "is new"].iter().any(|w| got.contains(w)) { Shown::Promise } else { Shown::Code };
        let right = ok && found == *shown && says.iter().all(|s| got.contains(s)) && before == (world.read("app/wave.toml"), world.read("app/wave.lock"));
        (!right).then(|| format!("{what}: wanted {shown:?} with {says:?}, got {found:?}:\n{got}"))
    });
}

/// Nothing changes before the owner accepts, and what does not check or asks for more is not accepted by the way.
#[test]
fn updates_wait_for_their_owner() {
    let world = World::new("updates");
    world.release("low", "1.0.0", &[]);
    world.release("one", "1.0.0", &[("low 1.0", "")]);
    world.program(&["one 1.0"]);
    holds(&world.wave("app", &["update", "--accept"]), true, &[]);
    holds(&world.wave("app", &["update", "one"]), true, &["`one` 1.0.0 is the newest version"]);
    holds(&world.wave("app", &["update", "odd"]), false, &["there is no `odd` under `[deps]`"]);
    holds(&world.wave("app", &["outdated"]), true, &["every dependency is the newest version there is"]);
    world.release("low", "1.1.0", &[]);
    world.release("one", "1.1.0", &[("low 1.1", "")]);
    world.release("one", "2.0.0", &[]);
    holds(&world.wave("app", &["outdated"]), true, &["low@1 1.0.0 -> 1.1.0\none@1 1.0.0 -> 1.1.0; 2.0.0 is of a later line\n"]);

    let before = (world.read("app/wave.toml"), world.read("app/wave.lock"));
    holds(&world.wave("app", &["update", "low"]), true, &["low 1.0.0 -> 1.1.0", "gets a row of its own under `[deps]`", "Nothing was changed"]);
    holds(&world.wave("app", &["update", "one"]), true, &["one 1.0.0 -> 1.1.0", "low 1.0.0 -> 1.1.0", "the program checks with it", "Nothing was changed", "wave update one --accept"]);
    holds(&world.wave("app", &["update", "one", "--major"]), true, &["one 1.0.0 -> 2.0.0", "low 1.0.0 is no longer brought along", "wave update one --major --accept"]);
    assert_eq!((world.read("app/wave.toml"), world.read("app/wave.lock")), before);
    holds(&world.wave("app", &["update", "one", "--accept"]), true, &["`one` is 1.1.0 now"]);
    assert_eq!(world.locked(), ["low@1 1.1.0", "one@1 1.1.0"]);
    assert_eq!(world.read("app/wave.toml"), before.0.replace("version = \"1.0\"", "version = \"1.1.0\""));
    assert_eq!(world.wave("app", &["run"]), (true, "220\n".into()));
    holds(&world.wave("app", &["update", "one"]), true, &["`one` 1.1.0 is the newest version of its line; there is 2.0.0, which `--major` would take"]);
    holds(&world.wave("app", &["update", "one", "--major", "--accept"]), true, &["`one` is 2.0.0 now"]);
    assert_eq!(world.locked(), ["one@2 2.0.0"]);

    // One that brings along what may do more, and later takes a version back.
    world.write("more/wave.toml", &world.settings("more", "1.0.0", "\"alloc\"", &[]));
    world.write("more/more.wave", "pub fn nothing(n: i64) -> i64 needs {} {\n    return n\n}\n");
    world.tag("more", "1.0.0");
    world.release("one", "2.1.0", &[]);
    let settings = world.settings("one", "2.2.0", "", &[("more 1.0", "\"alloc\"")]);
    world.write("one/wave.toml", &settings.replace("needs = []\n\n", "needs = []\nwithdrawn = [\"2.0.0\"]\n\n"));
    world.tag("one", "2.2.0");
    holds(&world.wave("app", &["outdated"]), true, &["one@2 2.0.0 -> 2.2.0; WITHDRAWN by its author"]);
    holds(&world.wave("app", &["update", "one", "--accept"]), false, &["effects   alloc is new, and above the ceiling", "more 1.0.0 is brought along, and may need alloc", "Nobody has allowed alloc. ", "wave update one --accept --allow alloc"]);
    assert_eq!(world.locked(), ["one@2 2.0.0"]);
    holds(&world.wave("app", &["update", "one", "--accept", "--allow", "alloc"]), true, &["`one` is 2.2.0 now"]);
    assert!(world.read("app/wave.toml").contains("needs = [\"alloc\"] }"));
}

/// A repaired hole reaches a program whose author never heard of the package: by a row of its own, and nothing else changes.
#[test]
fn an_unsafe_version_is_told_and_replaced() {
    let world = World::new("unsafe");
    world.release("low", "1.0.0", &[]);
    world.release("one", "1.0.0", &[("low 1.0", "")]);
    world.program(&["one 1.0"]);
    holds(&world.wave("app", &["update", "--accept"]), true, &[]);
    let settings = world.settings("low", "1.0.1", "", &[]).replace("needs = []\n\n", "needs = []\nunsafe = { \"1.0.0\" = \"writes\toutside of memory\" }\n\n");
    world.write("low/wave.toml", &settings);
    world.tag("low", "1.0.1");
    // Nobody has asked yet, and `ci` asks nobody.
    let quiet = world.wave("app", &["ci"]);
    assert!(quiet.0 && !quiet.1.contains("unsafe"), "{}", quiet.1);
    holds(&world.wave("app", &["outdated"]), false, &["low@1 1.0.0 -> 1.0.1; WITHDRAWN by its author, so do not use it any longer. It is UNSAFE: writes outside of memory"]);
    holds(&world.wave("app", &["ci"]), true, &["low@1 1.0.0 is unsafe, says its author: writes outside of memory", "lock      fine: `wave.lock` has 2 packages"]);
    let before = world.read("app/wave.toml");
    holds(&world.wave("app", &["update", "low", "--accept"]), true, &["`low` is 1.0.1 now"]);
    assert_eq!(world.locked(), ["low@1 1.0.1", "one@1 1.0.0"]);
    let row = format!("low = {{ git = \"{}\", version = \"1.0.1\", needs = [] }}\n", world.address("low"));
    assert_eq!(world.read("app/wave.toml").replace(&row, ""), before);
    holds(&world.wave("app", &["outdated"]), true, &["every dependency is the newest version there is"]);
    let clean = world.wave("app", &["ci"]);
    assert!(clean.0 && !clean.1.contains("unsafe"), "{}", clean.1);
}

/// Whoever adds or updates a package that answers for its C says so by its name, as with an effect.
#[test]
fn trust_is_asked_for() {
    let world = World::new("trust");
    let vouch = |version: &str, c: &str| {
        world.write("deep/wave.toml", &(world.settings("deep", version, "\"ffi\"", &[]) + c));
        world.write("deep/deep.h", "int deep_one(void);\n");
        world.write("deep/deep.c", "#include \"deep.h\"\nint deep_one(void) { return 1; }\n");
        world.write("deep/deep.wave", &format!("extern \"c\" fn deep_one() -> c_int needs {{ ffi }}\n\npub fn which() -> i64 needs {{}} {{ {} }}\n", if c.is_empty() { "1" } else { "i64(deep_one())" }));
        if c.is_empty() { world.write("deep/deep.wave", "pub fn which() -> i64 needs {} { 1 }\n"); }
        world.tag("deep", version);
    };
    const C: &str = "\n[c]\nlibrary = \"deep\"\nheaders = [\"deep.h\"]\nsources = [\"deep.c\"]\nvouches = true\n";
    vouch("1.0.0", "");
    vouch("1.1.0", C);
    world.program(&[]);
    world.write("app/main.wave", "fn main() needs {} { }\n");
    let (address, before) = (world.address("deep"), world.read("app/wave.toml"));
    holds(&world.wave("app", &["add", &address, "1.1.0"]), true, &["its C      is what it answers for", "`trust` under `[package]` gets deep", "--accept --trust deep"]);
    holds(&world.wave("app", &["add", &address, "1.1.0", "--accept"]), false, &["Nobody has said to trust the C of deep. Nothing was changed"]);
    assert_eq!(world.read("app/wave.toml"), before);
    holds(&world.wave("app", &["add", &address, "1.1.0", "--accept", "--trust", "deep"]), true, &["`deep` was added"]);
    assert!(world.read("app/wave.toml").contains("trust = [\"deep\"]") && world.read("app/wave.lock").contains("vouches = true"));
    holds(&world.wave("app", &["ci"]), true, &["trusts the C of deep 1.1.0"]);
    // With the last that needs it goes the trust.
    holds(&world.wave("app", &["remove", "deep"]), true, &[]);
    assert!(world.read("app/wave.toml").contains("trust = []"));
    holds(&world.wave("app", &["add", &address, "1.0.0", "--accept", "--allow", "ffi"]), true, &["`deep` was added"]);
    holds(&world.wave("app", &["update", "deep", "--accept"]), false, &["`deep` answers for C of its own, and wants to be trusted with that", "wave update deep --accept --trust deep"]);
    holds(&world.wave("app", &["update", "deep", "--accept", "--trust", "deep"]), true, &["`deep` is 1.1.0 now"]);
    holds(&world.wave("app", &["check"]), true, &[]);
}

/// Changes of a package after 1.4.2 and after 0.4.2, and the lowest versions that may follow.
#[test]
fn publishing_says_the_lowest_version() {
    const CODE: &str = "fn more(n: i64) -> bool needs {} {\n    return n > 0\n}\n\npub fn same(n: i64) -> i64 needs {}\n    requires more(n)\n{\n    return n\n}\n";
    let rows: &[(&str, &str, &str, &str, Option<&str>)] = &[
        ("return n\n", "return n + 0\n", "1.4.3", "0.4.3", None),
        ("fn more", "pub fn more", "1.5.0", "0.4.3", None),
        ("pub fn same", "fn same", "2.0.0", "0.5.0", None),
        ("needs {}\n    requires", "needs { alloc }\n    requires", "2.0.0", "0.5.0", None),
        // Nobody but the author can tell, and may say that it breaks others.
        ("n > 0", "n >= 1", "1.5.0", "0.4.3", Some("0.5.0")),
    ];
    for (i, (from, to, one, zero, unknown)) in rows.iter().enumerate() {
        for (last, next) in [("1.4.2", one), ("0.4.2", zero)] {
            let world = World::new(&format!("publish{i}_{last}"));
            let commit = |version: &str, code: &str| {
                world.write("kit/wave.toml", &world.settings("kit", version, "\"alloc\"", &[]));
                world.write("kit/kit.wave", code);
                world.git("kit", &["add", "-A"]);
                world.git("kit", &["commit", "-q", "--allow-empty", "-m", version]);
            };
            std::fs::create_dir_all(world.0.join("kit")).unwrap();
            world.git("kit", &["init", "-q"]);
            commit(last, CODE);
            holds(&world.wave("kit", &["publish"]), true, &[&format!("kit {last} has the tag `v{last}`"), &format!("git push origin v{last}")]);
            let code = CODE.replacen(from, to, 1);
            commit(last, &code);
            holds(&world.wave("kit", &["publish"]), false, &[&format!("compared with {last}"), &format!("The next version is {next} or a higher one")]);
            commit(next, &code);
            if unknown.is_some() {
                holds(&world.wave("kit", &["publish"]), false, &["unknown", "Nobody but the author can say", "`wave publish --accept`"]);
                assert!(!world.git("kit", &["tag"]).contains(*next));
            }
            let words: &[&str] = if unknown.is_some() { &["publish", "--accept"] } else { &["publish"] };
            holds(&world.wave("kit", words), true, &[&format!("kit {next} has the tag `v{next}`")]);
            assert_eq!(world.git("kit", &["rev-parse", &format!("v{next}")]), world.git("kit", &["rev-parse", "HEAD"]));
        }
    }
}

/// What nobody could use gets no tag.
#[test]
fn only_what_others_can_use_is_published() {
    let world = World::new("unpublished");
    world.release("low", "1.0.0", &[]);
    world.write("kit/kit.wave", "pub fn same(n: i64) -> i64 needs {} {\n    return n\n}\n");
    world.write("kit/wave.toml", &world.settings("kit", "1.0.0", "", &[]));
    let commit = || {
        world.git("kit", &["add", "-A"]);
        world.git("kit", &["commit", "-q", "-m", "it"]);
    };
    world.git("kit", &["init", "-q"]);
    commit();
    let good = world.read("kit/kit.wave");
    let settings = world.read("kit/wave.toml");
    for (file, text, committed, says) in [
        ("kit.wave", good.replace("return n", "return m"), false, "some files are not committed"),
        ("kit.wave", good.replace("return n", "return m"), true, "it does not check for others:\n  kit.wave:2:12: E0101"),
        ("wave.toml", settings.clone() + "low = { path = \"../low\", needs = [] }\n", true, "`low` has only a `path`"),
        ("examples/one.wave", "import kit\nimport term\n\nfn main() needs { alloc, io.term } {\n    term.print(\"{kit.other(1)}\")\n}\n".into(), true, "examples/one.wave:5"),
        ("nul", String::new(), true, "a package cannot have a file `nul`"),
    ] {
        let old = world.read(&format!("kit/{file}"));
        world.write(&format!("kit/{file}"), &text);
        if committed {
            commit();
        }
        holds(&world.wave("kit", &["publish"]), false, &[says]);
        assert_eq!(world.git("kit", &["tag"]), "");
        if old.is_empty() { std::fs::remove_file(world.0.join("kit").join(file)).unwrap() } else { world.write(&format!("kit/{file}"), &old) }
        if committed {
            commit();
        }
    }
    holds(&world.wave("kit", &["publish"]), true, &["kit 1.0.0 has the tag `v1.0.0`"]);
}
