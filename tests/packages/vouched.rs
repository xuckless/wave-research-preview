//! C that a package answers for. `app` uses `calc`, which does, by itself and through `web`, and no signature says `ffi`.

use super::*;

const PATH: &str = "eight_times -> four_times -> twice -> calc_twice";
const EACH: &str = "fn each(v: slice[i64], f: fn(i64) -> i64 needs {}) needs { par } {\n    par for x in v { _ = f(x) }\n}\n";
const ALONE: (&str, &str, &str) = ("calc/wave.toml", "threads = true\n", "");
const WORK: &str = "interface work {\n    fn done(x: self) -> i64 needs {}\n}\n\ntype job = struct { n: i64 }\n\nimpl work for job {\n    fn done(x: job) -> i64 needs {} { calc.twice(x.n) }\n}\n";

/// What is changed in the files, what stands behind the program, and what the first finding says, or nothing where all is fine.
/// A file that an empty text is taken from is new.
type Case = (&'static [(&'static str, &'static str, &'static str)], &'static [&'static str], &'static [&'static str]);

const CASES: &[Case] = &[
    // Both have to say it, and what a package in between says does not count.
    (&[("app/wave.toml", "trust = [\"calc\"]\n", "")], &[], &["wave.toml:1:1: E0550 `calc` answers for C that no signature shows", "write `trust = [\"calc\"]` under `[package]`"]),
    (&[("app/wave.toml", "trust = [\"calc\"]\n", ""), ("app/wave.toml", "calc = { path = \"../calc\", needs = [\"alloc\"] }\n", "")], &[], &["E0550 `calc`, which `web` brings along, answers for C"]),
    (&[("app/wave.toml", "[\"calc\"]", "[\"calc\", \"web\"]")], &[], &["E0810 no package `web` in this program answers for C"]),
    // Only at public functions, and only for C of its own.
    (&[("calc/calc.wave", "pub fn twice", "fn half(n: i64) -> i64 needs {} { i64(calc_twice(c_int(n))) / 4 }\n\npub fn twice")], &[], &["calc.wave:", "E0502"]),
    (&[
        ("calc/wave.toml", "vouches = true\nthreads = true\n", ""), ("app/wave.toml", "\"calc\"", "\"web\""), ("calc/calc.wave", "needs {}", "needs { ffi }"), ("calc/calc.wave", "needs { alloc }", "needs { alloc, ffi }"),
        ("web/web.h", "", "int web_own(void);\n"), ("web/web.c", "", "#include \"web.h\"\nint web_own(void) { return 1; }\n"),
        ("web/wave.toml", "trust = [\"calc\"]\n", ""), ("web/wave.toml", "needs = []\n", "needs = [\"ffi\"]\n"), ("web/wave.toml", "[deps]", "[c]\nlibrary = \"web\"\nheaders = [\"web.h\"]\nsources = [\"web.c\"]\nvouches = true\n\n[deps]"), ("web/wave.toml", "needs = [\"alloc\"] }", "needs = [\"alloc\", \"ffi\"] }"),
    ], &[], &["web.wave:4:8: E0502 this gets to C of `calc` without saying `ffi`: four_times -> twice -> calc_twice"]),
    // Several items at once.
    (&[ALONE], &[], &["E0712 the body of this `par for` needs C that a package answers for", PATH]),
    (&[], &[EACH, "fn go() needs { par } { each([1], eight_times) }\n"], &["E0503 this function needs C that a package answers for, which `each` does not allow", PATH]),
    (&[ALONE], &[EACH, "fn go() needs { par } { each([1], fn(n: i64) { eight_times(n) }) }\n"], &["E0503 this function needs C that a package answers for, which `each` does not allow", PATH]),
    (&[], &["fn go() needs { par } {\n    let c = calc.new_counter()\n    defer calc.close(move c)\n    par for x in [1, 2] { _ = calc.sum_of(c) + x }\n}\n"], &["E0710 `c` is from outside the `par for` and has something of C in it"]),
    (&[], &["fn go(few: mut slice[calc.counter]) needs { par } {\n    par for mut c in few { calc.count(mut c, 1) }\n}\n"], &[]),
    // What is given as a value tells the truth, and what is open takes it.
    (&[], &["type row = struct { f: fnptr(i64) -> i64 needs {} }\n\nfn go() -> row needs {} { row(f: calc.twice) }\n"], &["E0503", "calc_twice"]),
    (&[], &["type row = struct { f: fnptr(i64) -> i64 needs { ffi } }\n\nfn go() -> row needs {} { row(f: calc.twice) }\n"], &[]),
    (&[], &["fn once(f: fn(i64) -> i64) -> i64 needs { f } { f(1) }\n\nfn go() -> i64 needs {} { once(calc.twice) + once(fn(n: i64) { calc.twice(n) }) }\n"], &[]),
    (&[], &[WORK], &["E0503 `done` gets to C, which `work` does not allow: done -> twice -> calc_twice"]),
    (&[], &["type job = struct { n: i64 }\n\nimpl show for job {\n    fn show(x: job, out: mut string) needs { alloc } { append(mut out, \"{calc.twice(x.n)}\") }\n}\n"], &["E0503 `show` gets to C, which `show` does not allow"]),
    (&[], &["interface work {\n    fn done(x: self) -> i64 needs { ffi }\n}\n\ntype job = struct { n: i64 }\n\nimpl work for job {\n    fn done(x: job) -> i64 needs {} { calc.twice(x.n) }\n}\n\nfn two[w: work](x: w) -> i64 needs { w.done } { done(x) * 2 }\n\nfn go() -> i64 needs {} { two(job(n: 1)) }\n"], &[]),
    (&[("app/main.wave", "import web\n", "import web\nimport clock\nimport isolate\n")], &["fn go() -> i64 needs { alloc, io.clock } {\n    isolate.run(mb(1), ms(50), eight_times, 1) catch _ { 0 }\n}\n"], &["E0715 the work of an isolate needs C that a package answers for", PATH]),
    // What is computed while checking calls none.
    (&[], &["const EIGHT: i64 = eight_times(1)\n"], &["E0502 `eight_times` calls C, and what `check` computes calls none: eight_times -> four_times -> twice -> calc_twice"]),
    (&[], &["fn go(n: i64) -> i64 needs {}\n    requires eight_times(n) > 0\n{\n    n\n}\n"], &["E0502 `eight_times` calls C", PATH]),
    (&[], &["fn once(f: fn(i64) -> i64) -> i64 needs { f } { f(1) }\n\nconst EIGHT: i64 = once(eight_times)\n"], &["E0502 `once` calls C", PATH]),
];

fn changed(place: &Path, (edits, behind, _): &Case) {
    copy_all(&here("vouched"), place);
    for (path, from, to) in *edits {
        let path = place.join(path);
        let text = std::fs::read_to_string(&path).unwrap_or_default();
        std::fs::write(&path, if from.is_empty() { to.to_string() } else { text.replace(from, to) }).unwrap();
    }
    let main = place.join("app/main.wave");
    std::fs::write(&main, std::fs::read_to_string(&main).unwrap() + &behind.iter().map(|b| format!("\n{b}")).collect::<String>()).unwrap();
}

#[test]
fn nobody_loses_sight_of_c_that_is_vouched_for() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("vouched");
    let _ = std::fs::remove_dir_all(&dir);
    all_of(&CASES.iter().enumerate().collect::<Vec<_>>(), |(i, case)| {
        let place = dir.join(i.to_string());
        changed(&place, case);
        let (ok, text) = wave_in(&place.join("app"), &["check"]);
        let right = if case.2.is_empty() { ok } else { !ok && case.2.iter().all(|says| text.contains(says)) };
        (!right).then(|| format!("case {i}: wanted {:?}, got: {text}", case.2))
    });
}

/// That its C may run on several threads is a promise like any other.
#[test]
fn threads_are_promised() {
    let place = Path::new(env!("CARGO_TARGET_TMPDIR")).join("vouched_promise");
    let _ = std::fs::remove_dir_all(&place);
    copy_all(&here("vouched/calc"), &place);
    let settings = std::fs::read_to_string(place.join("wave.toml")).unwrap();
    let says = |settings: &str, words: &[&str]| {
        std::fs::write(place.join("wave.toml"), settings).unwrap();
        wave_in(&place, words).1
    };
    let alone = settings.replace("threads = true\n", "");
    says(&alone, &["accept"]);
    assert!(says(&settings, &["check"]).contains("strengthened calc.twice needs `one thread at a time for its C` no longer"));
    says(&settings, &["accept"]);
    assert!(says(&alone, &["check"]).contains("weakened calc.twice needs `one thread at a time for its C` is new"));
}

/// It runs, from several threads and under the sanitizers, and `ci` says whom the program trusts.
#[test]
fn c_that_is_vouched_for_runs() {
    let ci = wave_in(&here("vouched/app"), &["ci"]);
    assert!(ci.0 && ["trusts the C of calc 1.0.0", "compiled  fine: examples and tests: 2"].iter().all(|says| ci.1.contains(says)), "{}", ci.1);
    let facts = wave_in(&here("vouched/app"), &["facts", "main.wave", "main.eight_times"]).1;
    assert!(facts.contains(r#"{"effect": "ffi", "path": ["main.eight_times", "web@1.four_times", "calc@1.twice", "calc@1.calc_twice"], "vouched_by": "calc"}"#), "{facts}");
}
