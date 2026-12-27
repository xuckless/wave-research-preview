//! Every program under `tests/` and `examples/`, through the built `wave` command.

#[path = "../src/json.rs"]
mod json;
// What `json.rs` uses of it is less than there is.
#[allow(dead_code)]
#[path = "../src/unseen.rs"]
mod unseen;
#[path = "c/mod.rs"]
mod c;
#[path = "packages/mod.rs"]
mod packages;

use json::{Json, list, map, text};
use std::io::{BufRead, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// Where the programs are that pass, with the library's own first.
const GOOD: &[&str] = &["src/std", "tests/run", "tests/tasks", "tests/net", "tests/lib", "tests/explain", "tests/headers", "tests/c", "examples"];

/// The programs in a folder. One of several files is a folder of its own, and `wave` is given the file with its name.
fn programs(dir: &str) -> Vec<PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join(dir);
    let first = |p: PathBuf| if p.is_dir() { p.join(p.file_name().unwrap()).with_extension("wave") } else { p };
    let mut found: Vec<PathBuf> = std::fs::read_dir(root).unwrap().map(|f| first(f.unwrap().path())).filter(|p| p.extension().is_some_and(|e| e == "wave") && p.is_file()).collect();
    found.sort();
    assert!(!found.is_empty(), "no programs in {dir}");
    found
}

fn output(command: &mut Command) -> (bool, String) {
    let out = command.output().unwrap();
    (out.status.success(), String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr))
}

fn check(path: &Path) -> (bool, String) {
    output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("check").arg(path))
}

fn report(wrong: Vec<String>) {
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
}

/// Examples that use what the spec lists under "Later". They must be refused by name.
const LATER: &[&str] = &["blink"];

fn is_later(p: &Path) -> bool {
    p.parent().unwrap().ends_with("examples") && LATER.contains(&p.file_stem().unwrap().to_str().unwrap())
}

/// Whether it is linked with a library of its own, which this system may not have. `tests/c/mod.rs` builds those.
fn has_library(p: &Path) -> bool {
    p.with_file_name("wave.toml").exists()
}

#[test]
fn later_examples_are_refused_as_later() {
    let wrong = programs("examples").into_iter().filter(|p| is_later(p)).map(|p| (check(&p), p)).filter(|((ok, text), _)| *ok || text.lines().any(|l| !l.starts_with(' ') && !l.contains(": E0001 ")));
    report(wrong.map(|((_, text), p)| format!("{}: {text}", p.display())).collect());
}

#[test]
fn explain_names_the_modules_that_it_explains() {
    let explain = |word: &[&str]| output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("explain").args(word)).1;
    let said = explain(&[]);
    let listed = said.split_once("modules of the library: ").unwrap().1.trim_end().trim_end_matches('.');
    assert!(listed.contains("http") && listed.contains("json"), "{said}");
    all_of(&listed.split(", ").collect::<Vec<_>>(), |name| Some(explain(&[name])).filter(|text| text.starts_with("there is no")));
}

/// An error shows its line, and the line as each fix would leave it.
#[test]
fn errors_show_the_line_and_its_repair() {
    const ROWS: &[(&str, &[&str])] = &[
        ("copy_silent", &["    |     let b = a", "    |             ^", "    >     let b = move a", "    >     let b = copy a"]),
        ("hold_let", &["    |     append(mut s, \"x\")", "    |                ^", "    |     let word = trim(s)"]),
        ("poll_unused", &["    fix: say with `match` what happens to an `item`, when it is `empty` and when it is `over`. Only `_ = …` throws an item away, and says so"]),
        ("for_await_missing", &["    >     for await x in rx { n += len(x) }"]),
        ("for_await_turned", &["    >     for await x in rx { n += len(x) }"]),
        ("name_hides_library", &["    fix: this `entry` hides the function `entry` of the library; rename yours to call that one"]),
        ("variant_hidden_by_function", &["    > fn f() -> i64 fails net_err { fail net_err.refused }"]),
        ("variant_hidden_by_constant", &["    > fn f(e: net_err) -> bool { e == net_err.denied }"]),
        ("variant_hidden_by_struct", &["    fix: the `denied` of this file goes first; write `net_err.denied` for the variant"]),
        ("name_not_imported_written", &["    fix: add `import heap`"]),
        ("list_made_as_array", &["    >     var v: vec[i64] = [a, b]"]),
        ("text_as_bytes", &["    > fn sent(reply: string) -> i64 { size(bytes(reply)) }"]),
        ("option_of_view", &["    fix: `string?` with a `from` is a result that lends one or nothing, and `option[string]` gives one away"]),
        ("option_else", &["    fix: what an `option` holds is taken out by `match f() { some(x) => x, none => return none }`, or whatever leaves instead, and `f() else { … }` says the same in braces; `try f()` passes on a failure"]),
        ("while_let", &["    fix: a value is taken apart by `if x is some(y) { … }` or by `match x { some(y) => …, none => … }`, and in a `while true` an arm may `break`"]),
        ("capture_part_moved", &["    fix: a closure takes whole variables; take `ch` apart first, by its type: `let channel(tx, rx) = move ch` for a channel"]),
        ("main_passes_failure", &["    fix: `main` cannot fail: handle it with `catch e { … }`, once for all if they are in a function that `fails`"]),
        ("send_unmarked", &["    >         spawn(n, fn[move tx] { try await send(tx, 1) })"]),
        ("field_unnamed", &["    > fn f() -> p { p(x: 1) }"]),
        ("needs_none_said", &["    > fn f() needs { io.term } { term.print(\"x\") }"]),
        ("linear_early_return", &["    fix: hand it to `await fs.close(move …)`, or `defer` that call where it is made"]),
        ("with_needs_else", &["    fix: say what happens then: `else { }` if that is nothing"]),
        ("loop_takes_array", &["    fix: leave `move` out, or take them out one by one with `drain(move c, fn(x: move t) { … })`"]),
        ("derive_part", &["    fix: an `f64` has its place in every order as an `ordered.float`, also where it is not a number: `import ordered`"]),
        ("match_only_looks", &["    fix: take what is matched apart with `match move …`", "    >     match move v {"]),
        ("match_lent_result", &["    >         some(x) => copy x,"]),
        ("match_struct", &["    fix: take it apart with `let point(x, y) = …`"]),
        ("name_of_module_type", &["name_of_module_type.wave:2:6: E0102 `items` is a type of the library's module `items`"]),
        ("type_of_builtin_module", &["    > fn f(tx: channel.sender[i64]) -> i64 needs { par } { if offer(tx, 1) { 1 } else { 0 } }"]),
        ("struct_without_module", &["    >     let p = atomic.padded(value: 3)"]),
        ("type_as_value", &["type_as_value.wave:2:53: E0101 `channel.closed` is an enum, and not one of its values; it has `closed` (in `give`)"]),
        ("match_fresh_linear", &["match_fresh_linear.wave:7:20: E0402 `f` must be used up on every path, and this one drops it (in `size`)"]),
        ("match_move_fresh", &["    fix: leave the `move` out", "    >     match make(1) { some(x) => x, none => \"\" }"]),
        ("move_fresh", &["    > fn f() needs { alloc } { eat(make()) }"]),
        ("move_fresh_in_parentheses", &["    > fn f() needs { alloc } { eat((make())) }"]),
        ("arm_statement", &["    fix: this is a statement; where a value stands, put it in braces: `{ … }`"]),
        ("arm_assignment", &["    fix: this is a statement; where a value stands, put it in braces: `{ … }`"]),
        ("semicolon", &["    > fn f(a: i64) -> i64 { let b = a"]),
        ("move_one_path", &["    fix: use it up on both paths, or on neither"]),
        ("move_in_and", &["    fix: move a `copy`, or move it in an arm of an `if` or a `match`, whose other arms then drop it"]),
        ("given_then_used", &["3:5: a path that does not move it drops it here"]),
        ("given_to_task", &["on this path something still refers to it, so it cannot be dropped", "    fix: give what refers to it a copy, or move it on neither path"]),
        ("from_missing_owned", &["    > fn first(n: i64) -> option[string] needs { alloc } { if n > 0 { some(\"a\") } else { none } }"]),
        ("root_returned_optional", &["    fix: `string?` only lends; return `option[string]` to give a value away"]),
        ("try_and_catch", &["    >     g(n) catch e { return }"]),
        ("closure_parameter", &["closure_parameter.wave:8:14: E0110 expected `mut fn(i64, mut string) fails string`, found `mut fn(u8, mut string)` (in `f`)"]),
        ("closure_signature", &["    fix: what a closure gives, how it fails and what it needs follow from where it is passed, so it is `fn(x: i64) { … }`"]),
        ("hold_two_closures", &["    fix: a closure holds what it uses for the whole call; do both in one closure, or give each a variable of its own"]),
        ("access_option_opened", &["    fix: write `match x { some(y) => …, none => … }`"]),
        ("access_as_option", &["    fix: open it, and give away a copy: `with x = … { some(copy x) } else { none }`"]),
        ("alternatives_next_line", &["    fix: to go on in the next line, end this one with `|`"]),
        ("catch_without_value", &["    fix: this gives no value: end it with a `i64`, or leave with `return` or `fail`"]),
        ("array_pushed", &["array_pushed.wave:4:14: E0110 expected `vec[i64]`, found `array[i64, 2]` (in `three`)", "    >     var v: vec[i64] = [a, b]"]),
        ("linear_moved_on", &["    fix: hand it to `await fs.discard(move …)` or `await fs.persist(move …)`, or `defer` that call where it is made; where it is moved on further down, write `errdefer` there instead"]),
        ("name_from_elsewhere_none", &["    fix: here it is `not is_some(o), or a `match` with an arm for `none``"]),
        ("stored_option_of_view", &["    fix: write `option[string]`, which owns what it holds"]),
        ("lines_alike", &["lines_alike.wave:2:1: E0613 this test failed: line 4: this assertion is false: the sides are a\\n and a\\\\n (in `body`)"]),
        ("type_alias", &["    fix: a type has no second name; write it out where it is used, or put it into a `struct`"]),
        ("syntax_brace_json", &["    > fn f() -> string { r#\"{\"a\": {\"b\": \"\\n\"}}\"# }"]),
        ("syntax_brace_empty", &["    fix: or write the whole text raw, where nothing is special: `r#\"…\"#`"]),
        ("syntax_brace_object", &["    fix: or write the whole text raw, where nothing is special: `r#\"…\"#`"]),
        ("raw_without_marks", &["    > fn f() -> string { r#\"C:\\new\"# }"]),
        ("raw_never_closed", &["raw_never_closed.wave:2:20: E0002 this raw text is never closed; it ends at the first `\"##`"]),
        ("raw_never_closed_in_value", &["raw_never_closed_in_value.wave:2:47: E0002 this raw text is never closed; it ends at the first `\"#`"]),
        ("raw_text_before", &["raw_text_before.wave:7:7: E0101 there is no `gone` here (in `f`)", "    | é\"#} {gone}\"", "    |       ^"]),
        ("unused_result", &["    fix: discard it with `_ = …`", "    >     _ = g()"]),
        ("const_breaks_contract", &["const_breaks_contract.wave:5:19: E0615 `each` cannot be computed: this `requires` of `share` is false: the sides are 0 and 0 (in `each`)", "const_breaks_contract.wave:3:14: it stops here, in `share`"]),
        ("variant_namesake", &["    fix: this `refused` is the one of `net_err`, and that of `bad` is written `bad.refused`"]),
        ("variant_of_union", &["    > fn go() fails disk | line { fail disk.denied }", "    > fn go() fails disk | line { fail line.denied }"]),
        ("variant_of_uncovered", &["variant_of_uncovered.wave:6:28: E0111 this match does not cover `line.denied` (in `told`)"]),
        ("name_of_two_interfaces", &["name_of_two_interfaces.wave:7:26: E0107 `left` and `right` each have a `get` for this argument, and the call does not say which (in `go`)"]),
        ("match_struct_error", &["match_struct_error.wave:9:23: E0111 this match does not cover `at` (in `told`)", "    fix: no pattern names the error `at`, which has no variants, so only an arm `_` covers it"]),
        ("match_open_error", &["    fix: `e` may stand for any error, so only an arm `_` covers it"]),
        ("effect_method_unknown", &["effect_method_unknown.wave:4:31: E0101 no bound of `s` has a method `drow`", "    > fn go[s: shape](x: s) needs { s.draw } { draw(x) }"]),
        ("fails_method_unknown", &["    > fn go[s: job](x: s) fails s.run { run(x) catch _ { } }"]),
        ("range_open", &["    fix: a range has both its ends, and only between the brackets of a slice may one be left out: `v[a..]`, `v[..b]`"]),
        ("error_in_module", &["error_in_module/geo/units.wave:1:24: E0110 expected `i64`, found `string` (in `mile`)", "    | pub fn mile() -> i64 { \"far\" }"]),
        ("module_circle_private", &["module_circle_private/land.wave:3:45: E0127 `secret` is private to the module `module_circle_private` (in `one`)"]),
        ("module_circle_constant", &["module_circle_constant/land.wave:3:22: E0615 `land.far` cannot be computed: `near` is defined by itself (in `land.far`)"]),
        ("module_missing", &["tests/reject/module_missing/geo/shapes.wave`"]),
        ("module_twice", &["module_twice.wave:3:8: E0902 `units` is imported twice", "module_twice.wave:2:8: the first one"]),
        ("module_type_bare", &["    > fn f(l: units.length) -> i64 { l.n }"]),
        ("module_type_like_module", &["    > fn f(t: tree) -> i64 { t.n }"]),
        ("modules_same_type_name", &["the two sides differ: `land.mile` and `sea.mile` (in `f`)"]),
        ("private_field_read", &["E0127 the field `n` of `units.length` is private to the module `units` (in `f`)", "    fix: write `pub` in front of it there, or let a public function of `units` do this"]),
        ("impl_of_neither", &["    fix: move this to `shapes` or `units`"]),
        ("comma_missing", &["    fix: `wave check --fix` makes each change here that needs no decision, 3 in all"]),
        ("match_uncaught", &["    >     match catch await proc.run(proc.command(\"ls\", [])) {"]),
        ("match_after_try", &["    >     match catch half(3) {"]),
        ("param_mode_first", &["    > fn add(v: mut vec[i64], x: i64) needs { alloc } { push(mut v, x) }"]),
        ("send_linear", &["    fix: what must be used up goes in two steps: `with slot = try await reserve(tx) { put(move slot, move x) }`"]),
        ("module_function_unknown", &["    fix: it has `asked`, `command`, `pretend`, `pretend_asked`, `read`, `run`, `start`, `stop`, `wait`; `wave explain proc` shows each"]),
        ("semicolons", &["    >     let b = a", "    >     if b > 1 { return 1", "    fix: `wave check --fix` makes each change here that needs no decision, 3 in all"]),
        ("variant_names", &["    > type job = enum { waits(i64, text: string), over }"]),
        ("capture_part", &["    fix: a closure takes whole variables; give the part a name first: `with mut part = c.… { … fn[mut part] … }`"]),
        ("catch_nothing", &["    fix: leave it out", "    >     abs(-3)"]),
        ("move_part", &["    fix: take it apart with `let proc.finished(ending, out, error) = move …`, or swap it with `replace`"]),
        ("effect_carried", &[
            "    fix: add `suspend` to its `needs`, and so for what calls it: `middle`, `high`; `top` is public and needs it too, which is for its owner to allow",
            "    > fn low(n: i64) -> i64 needs { alloc, suspend, io.clock } {", "    > fn middle() -> i64 needs { alloc, suspend, io.clock } { await low(1) + await low(2) }",
            "    > fn high() needs { suspend, alloc, io.clock } {", "    >     await nursery n { spawn(n, fn() { _ = await middle() }) }",
            "    fix: add `io.clock` to its `needs`, which the change above does",
        ]),
    ];
    let wrong = ROWS.iter().flat_map(|(name, lines)| {
        let text = check(&programs("tests/reject").into_iter().find(|p| p.file_stem().unwrap() == *name).unwrap()).1;
        lines.iter().filter(|l| !text.lines().any(|t| t.ends_with(**l))).map(|l| format!("{name} does not show `{l}`:\n{text}")).collect::<Vec<_>>()
    });
    report(wrong.collect());
}

/// What follows from a mistake that was reported is not reported again.
#[test]
fn one_mistake_gives_one_error() {
    const ROWS: &[&str] = &["pattern_name_taken", "type_unknown_inside", "name_hides_library", "access_from_missing_passed", "option_undecided", "access_from_missing_given", "try_and_catch", "match_uncaught", "match_after_try", "hold_two_closures", "hold_inside_closure", "access_option_opened", "access_as_option", "const_breaks_contract", "const_cycle", "closure_refused_inside", "closure_returns_two", "fails_generic_twice", "variant_of_union_matched", "private_field_built", "private_field_taken_apart", "module_circle_private", "module_missing", "module_same_last_part", "private_type", "module_not_imported", "module_method_not_imported", "array_pushed", "name_of_library_type_used", "stored_option_of_view"];
    let wrong = programs("tests/reject").into_iter().filter(|p| ROWS.contains(&p.file_stem().unwrap().to_str().unwrap())).filter_map(|p| {
        let text = check(&p).1;
        (text.lines().filter(|l| !l.starts_with(' ')).count() != 1).then_some(text)
    });
    report(wrong.collect());
}

#[test]
fn good_programs_are_accepted() {
    let all: Vec<PathBuf> = GOOD.iter().copied().flat_map(programs).filter(|p| !is_later(p)).collect();
    all_of(&all, |p| Some(check(p)).filter(|(ok, _)| !ok).map(|(_, text)| format!("{}: {text}", p.display())));
}

/// What no repository can hold as a test file: a file that is too large, a pipe, a socket; and files of other packages.
#[cfg(unix)]
#[test]
fn a_constant_holds_only_a_file_of_its_package() {
    let root = std::env::temp_dir().join(format!("wave-embed-{}", std::process::id()));
    let put = |name: &str, text: &[u8]| {
        let to = root.join(name);
        std::fs::create_dir_all(to.parent().unwrap()).unwrap();
        std::fs::write(to, text).unwrap();
    };
    put("sizes/limit", b"");
    std::fs::File::options().write(true).open(root.join("sizes/limit")).unwrap().set_len(16 << 20).unwrap();
    std::fs::File::create(root.join("sizes/more")).unwrap().set_len((16 << 20) + 1).unwrap();
    assert!(Command::new("mkfifo").arg(root.join("sizes/pipe")).status().unwrap().success());
    std::os::unix::net::UnixListener::bind(root.join("sizes/socket")).unwrap();
    std::os::unix::fs::symlink("pipe", root.join("sizes/to_pipe")).unwrap();
    std::os::unix::fs::symlink("/dev/zero", root.join("sizes/device")).unwrap();
    for (file, wrong) in [("limit", None), ("more", Some("has 16777217 bytes")), ("pipe", Some("is no regular file")), ("socket", Some("is no regular file")), ("to_pipe", Some("is no regular file")), ("device", Some("leads out"))] {
        put("sizes/main.wave", format!("import embed\n\nconst held: slice[u8] = embed.bytes(\"{file}\")\n\nfn main() {{}}\n").as_bytes());
        let (ok, text) = check(&root.join("sizes/main.wave"));
        assert!(wrong.map_or(ok, |w| !ok && text.contains("E0905") && text.contains(w)), "{file}: {text}");
    }

    // A file of a package is found in that package, also where the program has one of the same name, and a changed one
    // changes what the package promises.
    let package = |name: &str, more: &str| format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\ntoolchain = \"0.3\"\nneeds = []\n{more}");
    put("lib/wave.toml", package("lib", "public = [\"lib\"]\n").as_bytes());
    put("lib/lib.wave", b"import embed\n\nconst own: str = embed.text(\"page\")\npub const page: str = embed.text(\"page\")\npub const size: i64 = len(own)\n");
    put("lib/page", b"of the lib");
    put("app/wave.toml", package("app", "\n[deps]\nlib = { path = \"../lib\", needs = [] }\n").as_bytes());
    put("app/page", b"of the app");
    put("app/main.wave", b"import lib\n\nfn main() {}\n\ntest \"its own\" { assert(lib.page == \"of the lib\" and lib.size == 10) }\n");
    let (ok, text) = check(&root.join("app/main.wave"));
    assert!(ok, "{text}");
    let wave_in = |args: &[&str]| output(Command::new(env!("CARGO_BIN_EXE_wave")).args(args).current_dir(root.join("lib")));
    assert!(wave_in(&["accept"]).0);
    put("lib/page", b"of the lib, changed");
    let (_, text) = wave_in(&["check"]);
    assert!(["lib.page", "lib.size"].iter().all(|def| text.contains(&format!("spec.lock: unknown {def} value"))), "{text}");
    std::fs::remove_dir_all(root).unwrap();
}

/// Links, which no program can make, are followed to where they end. `tests/run/real_paths` says where each of its
/// arguments leads, and then where it stands.
#[cfg(unix)]
#[test]
fn fs_says_where_a_path_leads() {
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::fs::symlink;
    let root = std::env::temp_dir().join(format!("wave-real-{}", std::process::id()));
    std::fs::create_dir_all(root.join("files/inner")).unwrap();
    std::fs::write(root.join("files/inner/target"), "x").unwrap();
    std::fs::write(root.join(std::ffi::OsStr::from_bytes(b"caf\xe9")), "x").unwrap();
    let real = std::fs::canonicalize(&root).unwrap().display().to_string();
    let link = |to: &Path, name: &str| symlink(to, root.join(name)).unwrap();
    link(Path::new("files/inner/target"), "relative");
    link(&root.join("files"), "absolute");
    link(Path::new("relative"), "chain");
    link(Path::new("loop"), "loop");
    link(Path::new("nowhere"), "dangling");
    link(Path::new(std::ffi::OsStr::from_bytes(b"caf\xe9")), "bytes");
    let looped = if cfg!(target_os = "macos") { "io_failed(62)" } else { "io_failed(40)" };
    let file = format!("{real}/files/inner/target");
    let asked: &[(&str, &str)] = &[
        ("relative", &file), ("chain", &file), ("absolute/inner/target", &file), ("files/inner/../../relative", &file),
        ("absolute/inner/..", &format!("{real}/files")), ("absolute/", &format!("{real}/files")), ("bytes", &format!("{real}/caf\0e9")),
        ("loop", looped), ("dangling", "not_found"), ("relative/", "not_a_directory"), ("chain/x", "not_a_directory"),
    ];
    let wanted: String = asked.iter().map(|a| format!("{}\n", a.1)).chain([format!("{real}\n")]).collect();
    let args = asked.iter().map(|a| a.0);
    let source = wave("tests/run/real_paths");
    let interpreted = Command::new(env!("CARGO_BIN_EXE_wave")).arg("run").arg(&source).args(args.clone()).current_dir(&root).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&interpreted.stdout), wanted, "{}", String::from_utf8_lossy(&interpreted.stderr));
    let built = build(&source, "real", &[]).unwrap();
    let compiled = sanitized(&built).args(args).current_dir(&root).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&compiled.stdout), wanted, "{}", String::from_utf8_lossy(&compiled.stderr));
    std::fs::remove_dir_all(root).unwrap();
}

/// The first line of a rejected program is `// CODE why`.
#[test]
fn bad_programs_are_rejected_with_their_code() {
    all_of(&programs("tests/reject"), |p| {
        let src = std::fs::read_to_string(p).unwrap();
        let code = src.split_whitespace().nth(1).unwrap().to_string();
        let (ok, text) = check(p);
        (ok || !text.contains(&format!(": {code} "))).then(|| format!("{}: wanted {code}, got: {text}", p.display()))
    });
}

/// Programs of one file that another file cannot have as they are.
const FIRST_ONLY: &[&str] = &[
    // `main` counts only in the first file, and the path that is looked for is another.
    "main_shape", "type_unknown_module",
    // This is a word of the language, so nobody can import it.
    "traps",
    // Inputs are made up from the full names of the types.
    "allowed_input_breaks",
    // Its `option` and that of the library have one name only here. It is refused in both, and what follows from it differs.
    "type_named_like_a_generic",
    // They compare the text of a type, which has the module in front.
    "generics", "library", "own_names", "shapes", "show_own", "text_in_place",
    // Only the first file gives C anything, so only there names can clash, or an export reach what is not built yet.
    "export_name_free", "export_name_trap", "export_name_types", "export_name_variant", "export_await_par", "export_keeps_dyn", "export_keeps_signal", "export_proc",
];

/// Whatever is found in a program is found in the same words when another file imports it.
#[test]
fn a_module_is_checked_like_a_program() {
    let all: Vec<PathBuf> = ["tests/reject", "tests/remark", "tests/run", "tests/tasks"].into_iter().flat_map(programs).filter(|p| !several(p) && !FIRST_ONLY.contains(&p.file_stem().unwrap().to_str().unwrap())).collect();
    all_of(&all, |p| {
        let name = p.file_stem().unwrap().to_str().unwrap();
        let first = copy(p, "as_module").with_file_name("first_file.wave");
        std::fs::write(&first, format!("import {name}\n")).unwrap();
        let found = |path: &Path| {
            let (_, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).args(["check", "--json"]).arg(path));
            let records: Vec<Json> = text.lines().map(|l| Json::read(l).unwrap_or_else(|| panic!("{l}"))).collect();
            // That nothing in the first file uses the import is no finding about the other.
            let records = records.iter().filter(|r| path != first || r.get("display").unwrap().get("file").is_some());
            records.map(|r| {
                let at = r.get("display").unwrap();
                format!("{:?}:{:?} {:?} {:?} {}", at.get("line"), at.get("col"), r.str("code"), r.str("def"), r.str("message").unwrap().replace(&format!("{name}."), ""))
            }).collect::<Vec<_>>()
        };
        let (alone, imported) = (found(p), found(&first));
        (alone != imported).then(|| format!("{name}: {alone:#?}\nimported: {imported:#?}"))
    });
}

/// The first line is `// WORD why`: the only kind of remark that `check` makes, or `nothing`.
#[test]
fn remarks_are_made_where_due() {
    let wrong = programs("tests/remark").into_iter().filter_map(|p| {
        let src = std::fs::read_to_string(&p).unwrap();
        let word = src.split_whitespace().nth(1).unwrap().to_string();
        let (ok, text) = check(&p);
        let right = if word == "nothing" { text.is_empty() } else { !text.is_empty() && text.lines().filter(|l| !l.starts_with(' ')).all(|l| l.contains(&format!(": {word} "))) };
        (!ok || !right).then(|| format!("{}: wanted {word}, got: {text}", p.display()))
    });
    report(wrong.collect());
}

/// What `--fix` may do without asking leaves the program without the error, and without a new one.
#[test]
fn mechanical_fixes_cure_what_they_are_for() {
    let mut cured = 0;
    let wrong = ["tests/reject", "tests/remark"].into_iter().flat_map(programs).filter_map(|p| {
        let records = |p: &Path| output(Command::new(env!("CARGO_BIN_EXE_wave")).args(["check", "--json"]).arg(p)).1;
        let before = records(&p);
        let safe = |l: &&str| l.contains(r#""class": "mechanical""#);
        let left = before.lines().filter(|l| l.contains(r#""code": "E"#) && !safe(l)).count();
        if before.lines().filter(safe).count() == 0 {
            return None;
        }
        cured += 1;
        let copy = copy(&p, "fixed");
        let (ok, _) = output(Command::new(env!("CARGO_BIN_EXE_wave")).args(["check", "--fix"]).arg(&copy));
        let after = records(&copy);
        (ok != (left == 0) || after.lines().filter(safe).count() > 0 || after.lines().count() > left).then(|| format!("{}: {before}became\n{after}", p.display()))
    });
    report(wrong.collect());
    assert!(cured > 9, "only {cured} programs have a mechanical fix");
}

/// Where a failure may be dropped, what to do is said and no edit is offered that drops it.
#[test]
fn no_edit_drops_a_failure() {
    const ROWS: &[(&str, &[&str])] = &[
        ("unused_check", &["test it, as in `if … { … }`, or hand it on. Only `_ = …` ignores it", "what happens when it is `none`", "what happens when it is an `err`"]),
        ("unused_status", &["C reports a failure in what it gives back"]),
        ("catch_empty", &["handle it here, or hand it on with `try`. Only `catch _ { }` ignores it"]),
    ];
    let wrong = ROWS.iter().filter_map(|(name, notes)| {
        let (_, records) = output(Command::new(env!("CARGO_BIN_EXE_wave")).args(["check", "--json"]).arg(wave(&format!("tests/reject/{name}"))));
        let fixes = records.lines().filter(|l| l.contains(r#""code": "E0115""#)).flat_map(|l| items(Json::read(l).unwrap().get("fixes")).to_vec()).collect::<Vec<_>>();
        let said = fixes.len() == notes.len() && fixes.iter().zip(*notes).all(|(f, note)| f.str("note").unwrap().contains(note) && items(f.get("ops")).is_empty());
        (!said).then(|| format!("{name}: {records}"))
    });
    report(wrong.collect());
}

/// A `requires` of a C function that takes `p` and `q`, where `q` is measured already, and the code that refuses it, if one
/// does. `n` is unsigned, `i` signed and `h` a struct with a `size`.
const MEASURES: &[(&str, &str)] = &[
    ("i64(n) <= len(p)", ""), ("len(p) > i64(n)", ""), ("i64(n) == len(p)", ""), ("n <= c_ulong(len(p))", ""), ("len(p) >= three", ""), ("len(p) > 0", ""),
    ("len(p) == len(q)", ""), ("i64(h.size) + i64(n) <= len(p)", ""), ("1 + (i64(n) - 1) * abs(i) <= len(p)", ""), ("(i64(n) + 7) / 8 <= len(p)", ""),
    ("min(i64(n), 16) <= len(p)", ""), ("max(i, 0) <= len(p)", ""), ("i >= 0 and i <= len(p)", ""), ("i64(q[0]) <= len(p)", ""),
    // True whatever the values are.
    ("len(p) >= 0", "E0601"), ("len(p) > -1", "E0601"), ("len(p) >= three - 3", "E0601"), ("len(p) >= i64(n) * 0", "E0601"), ("len(p) >= i64(n) % 1", "E0601"),
    ("len(p) >= i64(n) & 0", "E0601"), ("len(p) >= min(i64(n), 0)", "E0601"), ("len(p) >= -i64(n)", "E0601"), ("i64(n) - 9223372036854775807 <= len(p)", "E0601"),
    ("i64(n) <= len(p) or true", "E0601"), ("not (len(p) < 0)", "E0601"), ("if i > 0 { len(p) >= 0 } else { true }", "E0601"),
    // Not always true, and yet no demand on `p`, or one that need not hold.
    ("len(p) <= i64(n)", "E0802"), ("len(p) != i64(n)", "E0802"), ("i64(n) <= len(p) or i > 5", "E0802"), ("if i > 0 { i64(n) <= len(p) } else { false }", "E0802"),
    ("not (i64(n) > len(p))", "E0802"), ("len(p) >= i64(n) - i64(n)", "E0802"), ("i64(n) - i <= len(p)", "E0802"), ("len(p) >= 1 - i64(n)", "E0802"),
    ("len(p) >= i64(n) - len(q)", "E0802"), ("len(p) >= len(p) - 1", "E0802"), ("len(p) + i64(n) >= i64(n)", "E0802"), ("i64(n) <= len(p) * 1000", "E0802"),
    ("len(p) >= zero(i64(n))", "E0802"), ("len(p) >= round", "E0802"), ("trunc[u8](len(p)) >= 1", "E0802"), ("i64(p[0]) <= len(p)", "E0802"), ("len(q) >= len(p)", "E0802"),
];

#[test]
fn c_is_told_every_length() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("measures");
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("one.wave");
    let wrong = MEASURES.iter().filter_map(|(clause, code)| {
        // These two are refused themselves, though not before the clause was looked at.
        let round = if clause.contains("round") { "const round: i64 = again\nconst again: i64 = round\n" } else { "" };
        let program = format!("type head = extern struct {{ size: c_uint }}\nconst three: i64 = 1 + 2\n{round}\
            fn zero(n: i64) -> i64 needs {{}} {{ 0 * n }}\n\
            extern \"c\" fn f(p: mut slice[u8], q: slice[u8], n: c_ulong, i: i64, h: head) needs {{ ffi }}\n    requires i64(n) <= len(q)\n    requires {clause}\n");
        std::fs::write(&path, program).unwrap();
        let (ok, text) = check(&path);
        // Both codes name a clause that is always true.
        let right = if code.is_empty() { ok } else { !ok && text.contains(&format!(": {code} ")) && text.contains(": E0802 ") };
        (!right).then(|| format!("{clause}: wanted {code:?}, got: {text}"))
    });
    report(wrong.collect());
}

/// A folder for `of` that has nothing from an earlier run in it.
fn emptied(purpose: &str, of: &Path) -> PathBuf {
    let kind = if several(of) { of.parent().unwrap() } else { of }.parent().unwrap().file_name().unwrap().to_str().unwrap();
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(purpose).join(format!("{kind}-{}", of.file_stem().unwrap().to_str().unwrap()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// A copy of a program that a test may change. No two tests may take the same one for the same purpose.
fn copy(of: &Path, purpose: &str) -> PathBuf {
    let dir = emptied(purpose, of);
    if several(of) {
        let to = dir.join(of.file_stem().unwrap());
        copy_all(of.parent().unwrap(), &to);
        return to.join(of.file_name().unwrap());
    }
    let to = dir.join(of.file_name().unwrap());
    std::fs::copy(of, &to).unwrap();
    to
}

/// Every file of a program that is Wave.
fn files(program: &Path) -> Vec<PathBuf> {
    let mut all = vec![program.to_path_buf()];
    let mut folders = if several(program) { vec![program.parent().unwrap().to_path_buf()] } else { vec![] };
    while let Some(folder) = folders.pop() {
        let (inner, found): (Vec<_>, Vec<_>) = std::fs::read_dir(folder).unwrap().map(|f| f.unwrap().path()).partition(|p| p.is_dir());
        folders.extend(inner);
        all.extend(found.into_iter().filter(|p| p != program && p.extension().is_some_and(|e| e == "wave")));
    }
    all
}

/// Whether a program has a folder of its own.
fn several(program: &Path) -> bool {
    program.parent().unwrap().file_name() == program.file_stem()
}

fn copy_all(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for file in std::fs::read_dir(from).unwrap().map(|f| f.unwrap().path()) {
        let to = to.join(file.file_name().unwrap());
        if file.is_dir() { copy_all(&file, &to) } else { std::fs::copy(&file, &to).map(drop).unwrap() }
    }
}

fn edit(path: &Path, request: &str) -> Json {
    let mut run = Command::new(env!("CARGO_BIN_EXE_wave")).arg("edit").arg(path).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    run.stdin.take().unwrap().write_all(request.as_bytes()).unwrap();
    let out = run.wait_with_output().unwrap();
    let reply = Json::read(&String::from_utf8(out.stdout).unwrap()).unwrap();
    assert_eq!(reply.get("done"), Some(&Json::Bool(out.status.success())));
    reply
}

fn items(of: Option<&Json>) -> &[Json] {
    if let Some(Json::List(items)) = of { items } else { panic!("not a list: {of:?}") }
}

/// Operations on `tests/edit/bank.wave`, and what is wrong with them, or the file they make of it. In a request `BASE` is
/// the hash of the file, `PAY`, `AREA`, `ACCOUNT` and `SUMS` are those of definitions, and `OLD` is one of nothing.
const EDITS: &[(&str, Result<&str, &str>)] = &[
    (r#"{"base": "BASE", "ops": []}"#, Ok("bank.wave")),
    (r##"{"base": "BASE", "ops": [
        {"op": "replace_body", "def": "bank.pay", "expect": "PAY", "text": "if n>9{return}\na.cents-=n // all of it"},
        {"op": "replace_text", "def": "bank.shape for square.area", "expect": "AREA", "old": "s.side * 1", "new": "s.side*s.side"},
        {"op": "replace_text", "def": "bank.account", "expect": "ACCOUNT", "old": "cents: i64", "new": "cents:i64,name:string"},
        {"op": "replace_text", "def": "bank.account", "expect": "ACCOUNT", "old": "type account", "new": "type  account"},
        {"op": "replace_body", "def": "bank.test \"sums\"", "expect": "SUMS", "text": "assert len( r#\"{\n  \"#)==4"},
        {"op": "remove_import", "name": "term"}, {"op": "add_import", "name": "fs"}]}"##, Ok("bank.txt")),
    ("nonsense", Err("a request is")),
    (r#"{"base": "OLD", "ops": []}"#, Err("`base` is not the hash")),
    (r#"{"ops": []}"#, Err("`base` is not the hash")),
    (r#"{"base": "BASE", "ops": [{"op": "replace_body", "def": "bank.pay", "expect": "OLD", "text": ""}]}"#, Err("has changed since")),
    (r#"{"base": "BASE", "ops": [{"op": "replace_body", "def": "bank.pay", "text": ""}]}"#, Err("needs `expect`")),
    (r#"{"base": "BASE", "ops": [{"op": "replace_body", "def": "bank.pay", "expect": "PAY", "text": "a.cents -="}]}"#, Err("does not parse")),
    (r#"{"base": "BASE", "ops": [{"op": "replace_body", "def": "bank.pay", "expect": "PAY", "text": "}\nfn more() needs {} {"}]}"#, Err("neither add nor remove")),
    (r#"{"base": "BASE", "ops": [{"op": "replace_body", "def": "bank.account", "expect": "ACCOUNT", "text": ""}]}"#, Err("has no body")),
    (r#"{"base": "BASE", "ops": [{"op": "replace_text", "def": "bank.pay", "expect": "PAY", "old": "n", "new": "m"}]}"#, Err("times in `bank.pay`, not once")),
    (r#"{"base": "BASE", "ops": [{"op": "replace_text", "def": "bank.pay", "expect": "PAY", "old": "nothing", "new": "m"}]}"#, Err("stands 0 times")),
    (r#"{"base": "BASE", "ops": [
        {"op": "replace_body", "def": "bank.pay", "expect": "PAY", "text": ""},
        {"op": "replace_text", "def": "bank.pay", "expect": "PAY", "old": "-=", "new": "+="}]}"#, Err("change the same text")),
    // The first is fine, and is not made either.
    (r#"{"base": "BASE", "ops": [{"op": "replace_body", "def": "bank.pay", "expect": "PAY", "text": ""}, {"op": "add_import", "name": "term"}]}"#, Err("already imported")),
    (r#"{"base": "BASE", "ops": [{"op": "remove_import", "name": "fs"}]}"#, Err("is not imported")),
    (r#"{"base": "BASE", "ops": [{"op": "replace_body", "def": "bank.gone", "expect": "PAY", "text": ""}]}"#, Err("not exactly one `bank.gone`")),
    (r#"{"base": "BASE", "ops": [{"op": "rename", "def": "bank.pay"}]}"#, Err("no operation `rename`")),
];

#[test]
fn edits_are_made_whole_or_not_at_all() {
    let bank = wave("tests/edit/bank");
    let read = |p: &Path| std::fs::read_to_string(p).unwrap();
    // A stale request is how an agent learns the hashes.
    let names = [("PAY", "bank.pay"), ("AREA", "bank.shape for square.area"), ("ACCOUNT", "bank.account"), ("SUMS", "bank.test \"sums\"")];
    let ask = Json::List(names.iter().map(|n| map([("def", text(n.1))])).collect());
    let now = edit(&bank, &map([("base", text("OLD")), ("ops", ask)]).to_string());
    let hash = |name: &str| items(now.get("defs")).iter().find(|d| d.str("def") == Some(name)).unwrap().str("hash").unwrap().to_string();
    let wrong = EDITS.iter().filter_map(|(request, want)| {
        let path = copy(&bank, "edit");
        let request = names.iter().fold(request.replace("BASE", now.str("base").unwrap()), |r, (short, name)| r.replace(&format!("\"{short}\""), &format!("\"{}\"", hash(name))));
        let reply = edit(&path, &request);
        let (file, right) = match want {
            Ok(file) => (*file, reply.get("why") == Some(&Json::Null)),
            Err(why) => ("bank.wave", reply.str("why").is_some_and(|w| w.contains(why))),
        };
        (!right || read(&path) != read(&bank.with_file_name(file))).then(|| format!("{request}\n{reply}\n{}", read(&path)))
    });
    report(wrong.collect());
}

/// What `check --json` offers is what `edit` takes, once a definition and its hash are filled in, and it cures the error.
#[test]
fn offered_fixes_can_be_made_by_edit() {
    let records = |p: &Path| output(Command::new(env!("CARGO_BIN_EXE_wave")).args(["check", "--json"]).arg(p)).1.lines().map(|l| Json::read(l).unwrap()).collect::<Vec<_>>();
    let mut made = 0;
    let mut wrong = Vec::new();
    for p in programs("tests/reject") {
        let found = records(&p);
        for d in &found {
            let same = |all: &[Json]| all.iter().filter(|o| (o.str("code"), o.str("message")) == (d.str("code"), d.str("message"))).count();
            for f in items(d.get("fixes")).iter().filter(|f| d.str("def").is_some() && !items(f.get("ops")).is_empty()) {
                let path = copy(&p, "offered");
                let ops = items(f.get("ops")).iter().map(|op| {
                    let Json::Map(mut op) = op.clone() else { panic!("{op}") };
                    if !op.iter().any(|o| o.0 == "def") {
                        op.extend([("def".to_string(), text(d.str("def").unwrap())), ("expect".to_string(), text(d.str("def_hash").unwrap()))]);
                    }
                    Json::Map(op)
                });
                let base = edit(&path, "").str("base").unwrap().to_string();
                let reply = edit(&path, &map([("base", text(base)), ("ops", Json::List(ops.collect()))]).to_string());
                made += 1;
                if reply.get("done") != Some(&Json::Bool(true)) || same(&records(&path)) >= same(&found) {
                    wrong.push(format!("{}: {f}\n{reply}", p.display()));
                }
            }
        }
    }
    report(wrong);
    assert!(made > 45, "only {made} fixes with a change");
}

/// People see no change that does not help, as agents do not, and no advice that is refused where it was followed.
#[test]
fn a_change_that_does_not_help_is_not_shown() {
    for (name, shown, not) in [
        ("clause_calls_given", "fix: add `f` to its `needs`", "await f"),
        ("type_mismatch_sides", "a + i64(b)", "u8("),
        ("variant_of_union_payload", "`line.full`", "`disk.full`"),
        ("variant_without_enum", "write `encodings.base64.common`", "it has"),
        ("failure_of_parameter_in_defer", "fix: handle it with `catch e { … }`", "`try`"),
        // Only the signature has to say more then.
        ("rand_copied_silently", "`copy a`", "`move a`"),
    ] {
        let said = check(&wave(&format!("tests/reject/{name}"))).1;
        assert!(said.contains(shown) && !said.contains(not), "{said}");
    }
}

/// Each fix is tried, and yet a file with very many is told and mended soon.
#[test]
fn many_fixes_are_tried_soon() {
    const MANY: usize = 2000;
    let program = |call: &str| format!("fn f(n: i64) -> i64 needs {{ suspend }} {{ n }}\n\nfn main() needs {{ suspend }} {{\n{}}}\n", format!("    _ = {call}f(1)\n").repeat(MANY));
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join("many_fixes.wave");
    std::fs::write(&path, program("")).unwrap();
    let run = |how: &[&str]| output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("check").args(how).arg(&path));
    let (_, said) = run(&["--json"]);
    assert_eq!(said.matches(r#""class": "mechanical""#).count(), MANY);
    assert!(run(&[]).1.contains(&format!("{MANY} in all")));
    assert!(run(&["--fix"]).0);
    assert_eq!(std::fs::read_to_string(&path).unwrap(), program("await "));
}

/// In a program of several files each is changed, or none is.
#[test]
fn edits_reach_every_file() {
    let path = copy(&wave("tests/reject/module_fixes/module_fixes"), "edit");
    let folder = path.parent().unwrap();
    let texts = || ["module_fixes", "land", "geo/sea"].map(|f| std::fs::read_to_string(folder.join(f).with_extension("wave")).unwrap());
    let ask = list(["module_fixes.f", "land.one"].map(|def| map([("def", text(def))])));
    let now = edit(&path, &map([("base", text("OLD")), ("ops", ask)]).to_string());
    let hash = |i: usize| items(now.get("defs"))[i].str("hash").unwrap();
    let request = |last: &str| {
        let ops = format!(r#"{{"op": "replace_body", "def": "module_fixes.f", "expect": "{}", "text": "land.one()"}},
            {{"op": "replace_body", "def": "land.one", "expect": "{}", "text": "2-1"}}, {{"op": "remove_import", "in": "land", "name": "geo.sea"}}, {last}"#, hash(0), hash(1));
        format!(r#"{{"base": "{}", "ops": [{ops}]}}"#, now.str("base").unwrap())
    };
    let before = texts();
    for (last, why) in [
        (r#"{"op": "add_import", "in": "sea", "name": "term"}"#, "there is no module `sea`"),
        (r#"{"op": "remove_import", "in": "geo.sea", "name": "term"}"#, "`term` is not imported"),
        (r#"{"op": "replace_body", "def": "geo.sea.two", "expect": "OLD", "text": "1"}"#, "has changed since"),
    ] {
        let reply = edit(&path, &request(last));
        assert!(reply.str("why").is_some_and(|w| w.contains(why)), "{reply}");
        assert_eq!(texts(), before);
    }
    let reply = edit(&path, &request(r#"{"op": "add_import", "in": "geo.sea", "name": "term"}"#));
    assert_eq!(reply.get("why"), Some(&Json::Null), "{reply}");
    let [root, land, sea] = &before;
    let wanted = [root.replace("one()", "land.one()"), land.replace("import geo.sea\n", "").replace("sea.two() - mile", "2 - 1"), format!("import term\n\n{sea}")];
    assert_eq!(texts(), wanted);
}

/// `--fix` writes to every file or, when one of them cannot be written, to none.
#[cfg(unix)]
#[test]
fn a_fix_is_made_in_all_files_or_in_none() {
    use std::os::unix::fs::PermissionsExt;
    let path = copy(&wave("tests/reject/module_fixes/module_fixes"), "unwritable");
    let land = path.with_file_name("land.wave");
    let (texts, mode) = (|| [&path, &land].map(|p| std::fs::read_to_string(p).unwrap()), |m| std::fs::set_permissions(&land, PermissionsExt::from_mode(m)).unwrap());
    let before = texts();
    mode(0o444);
    let (ok, said) = output(Command::new(env!("CARGO_BIN_EXE_wave")).args(["check", "--fix"]).arg(&path));
    let after = texts();
    mode(0o644);
    // Root may write to it all the same.
    assert!(ok != (after == before), "{said}");
}

/// A question about `tests/ask/shop.wave`, or about another program there, and parts of the answer. Sizes and widths depend on the processor, so only whether there is one is written here.
const ASKED: &[(&str, &[&str], &[&str])] = &[
    // An effect is followed to the library, through an interface, and to where a parameter brings it in.
    ("shop", &["facts", "shop.show"], &[r#"{"effect": "io.fs", "path": ["shop.show", "shop.load", "fs.open"]}"#, r#"{"trap": "memory", "path": ["shop.show", "shop.load", "fs.read_all"]}"#, r#""frame": {"bytes": "#, r#""stack": {"bytes": "#]),
    ("shop", &["facts", "shop.bill"], &[r#"{"effect": "alloc", "path": ["shop.bill", "shop.cost", "shop.pricing for flat.price"]}"#, r#"{"trap": "overflow", "path": ["shop.bill", "shop.cost", "shop.pricing for flat.price"]}"#, r#""checks": []"#]),
    ("shop", &["facts", "shop.each"], &[r#"{"effect": "f", "path": ["shop.each"]}"#, r#"{"trap": "in `f`", "path": ["shop.each"]}"#, r#""stack": {"why": "nothing is known of the stack under `f`"}"#, r#""nth": 1, "why": "call"#]),
    ("shop", &["facts", "shop.cost"], &[r#"{"effect": "p.price", "path": ["shop.cost"]}"#, r#"{"trap": "in `p.price`""#]),
    ("shop", &["facts", "shop.quote"], &[r#"{"effect": "alloc", "path": ["shop.quote", "pricing.price"]}"#, "in `price` of a `dyn[pricing]`"]),
    ("shop", &["facts", "shop.choose"], &[r#"{"trap": "overflow", "path": ["shop.choose", "shop.half"]}"#, r#"{"trap": "in `run`, a `fnptr`", "path": ["shop.choose"]}"#]),
    // Declared, and not used.
    ("shop", &["facts", "shop.idle"], &[r#"{"effect": "io.term", "path": null}"#]),
    // What Clang can prove is not listed, and what stands in a type's invariant names the type.
    ("shop", &["facts", "shop.half"], &[r#""checks": [{"trap": "overflow", "text": "n / 2 + 1 + n", "nth": [1]}]"#]),
    ("shop", &["facts", "shop.share"], &[r#""traps": [{"trap": "contract", "path": ["shop.share"]}]"#, r#""checks": [{"trap": "contract", "text": "of > 0 and of < limit", "nth": [1]}]"#]),
    ("shop", &["facts", "shop.restock"], &[r#"{"trap": "contract", "def": "shop.item", "text": "count >= 0", "nth": [1]}"#]),
    ("shop", &["facts", "shop.shuffle"], &[r#"{"trap": "index", "text": "swap(mut b, i, 0)", "nth": [1]}"#, r#"{"trap": "overlap", "text": "pair(mut b, i, 1)", "nth": [1]}"#]),
    ("shop", &["facts", "shop.steps"], &[r#"{"trap": "stack", "path": ["shop.steps"]}"#, r#""stack": {"why": "`steps` calls itself"}"#]),
    ("shop", &["facts", "shop.nested"], &[r#""stack": {"why": "copying, comparing"#]),
    // Boxes in boxes are freed by a loop, and so are lists in lists.
    ("shop", &["facts", "shop.freed"], &[r#""stack": {"bytes": "#]),
    ("shop", &["facts", "shop.felled"], &[r#""stack": {"bytes": "#]),
    // Loops: one that becomes a call of the runtime, one that Clang widens, one it does not, and one in an `iter fn`.
    ("shop", &["facts", "shop.hand_out"], &[r#""drops": [{"name": "name", "text": "if many { push_twice(move name) } else { 0 }", "nth": 1, "arm": 2}]"#]),
    ("shop", &["facts", "shop.total"], &[r#"{"text": "for x in v { t += x }", "nth": 1, "width": "#]),
    ("shop", &["facts", "shop.mix"], &[r#"{"text": "for i in 0..len(v) { v[i] = v[i] ^ key }", "nth": 1, "width": "#, r#""traps": []"#]),
    ("shop", &["facts", "shop.clear"], &[r#"{"text": "for i in from..to { v[i] = 0 }", "nth": 1, "why": "Clang calls `memset` instead"}"#]),
    // One with checks that are looked at before it or once in a while, and still listed.
    ("shop", &["facts", "shop.plus"], &[r#"{"text": "for i in 0..len(v) { v[i] = by[i] + 1 }", "nth": 1, "width": "#, r#"{"trap": "index", "text": "by[i]", "nth": [1]}"#]),
    ("shop", &["facts", "shop.walked"], &[r#"{"text": "while i < len(v) {", "nth": 1, "width": "#, r#"{"trap": "index", "text": "by[i]", "nth": [1]}"#]),
    ("shop", &["facts", "shop.sum_evens"], &["`evens` runs it, in loops of its own"]),
    ("shop", &["facts", "shop.evens"], &[r#""traps": []"#, r#""frame": {"why": "it becomes part of each function that opens it"}"#]),
    ("shop", &["facts", "shop.unused"], &[r#""frame": {"why": "no function here uses it with types that are known"#]),
    ("shop", &["facts", "shop.first"], &[r#""frame": {"bytes": "#, r#"{"trap": "index", "text": "v[0]", "nth": [1]}"#]),
    ("shop", &["facts", "shop.ticket"], &[r#""linear": true, "consumers": ["shop.close"]"#]),
    ("shop", &["facts", "shop.item"], &[r#""linear": false, "consumers": []"#]),
    ("shop", &["facts", "shop.limit"], &[r#""why": "`shop.limit` is neither"#]),
    ("shop", &["facts", "show"], &[r#""why": "there is not exactly one `show` here; its full name is `shop.show`"#]),
    ("shop", &["facts", "shop.gone"], &[r#""why": "there is not exactly one `shop.gone` here"#]),
    ("broken", &["facts", "broken.half"], &[r#""why": "the program is refused, first at line 2: E0101"#]),
    // A raw text of several lines moves nothing.
    ("raw", &["facts", "raw.third"], &[r#"{"trap": "index", "text": "v[2]", "nth": [1]}"#]),
    ("raw", &["context", "raw.sample"], &[r##""source": "const sample: str = r#\"{\n  \"a\": [1, {}]\n}\"#"##, r#""callers": [{"def": "raw.third", "text": "let n = len(sample)"}"#]),
    // Signatures and clauses without bodies, whole types, the nearest tests that pass, and the line of each call.
    ("shop", &["context", "shop.sell"], &[r#""base": "h:"#, r#""checked": true"#, r#"{"def": "shop.item", "text": "type item = struct { name: string, count: i64 }\n    invariant count >= 0"}"#, r#""examples": [{"def": "shop.test \"a sale\"""#, r#"{"def": "shop.test \"all sales\"""#, r#""callers": [{"def": "shop.sell_all", "text": "for mut i in s.items { try sell(mut i) }"}], "omitted": []"#]),
    ("shop", &["context", "shop.average"], &[r#""uses": [{"def": "shop.total", "text": "fn total(v: slice[i64]) -> i64"}, {"def": "slice.len", "text": "fn len[t: any](v: slice[t]) -> i64"}]"#]),
    ("shop", &["context", "shop.halves"], &[r#"{"def": "shop.share", "text": "fn share(n: i64, of: i64) -> i64\n    requires of > 0 and of < limit\n    example share(7, 2) == 3\n    traps share(7, 0)"}"#]),
    // Two examples of its own are enough. One that fails is no example.
    ("shop", &["context", "shop.share"], &[r#""examples": []"#, r#"{"def": "shop.limit", "text": "const limit: i64 = 100"}"#]),
    ("shop", &["context", "shop.steps"], &[r#""examples": [], "callers": [{"def": "shop.test \"wrong\"", "text": "assert steps(3) == 4"}]"#]),
    ("shop", &["context", "shop.load"], &[r#"{"def": "fs.file", "text": "type fs.file = linear struct { }"}"#, r#"{"def": "fs.open""#]),
    ("shop", &["context", "shop.pricing for flat.price"], &[r#"{"def": "shop.cost", "text": "price(by, count)"}"#, r#"{"def": "shop.quote", "text": "price(by, 1)"}"#]),
    // A method that is known where it is called, and a function that waits for its tasks.
    ("bells", &["context", "bells.ring"], &[r#""checked": true"#, r#"{"def": "bells.part for bell.seen", "text": "fn seen(p: bell) -> bool"}"#]),
    ("bells", &["facts", "bells.ring"], &[r#"{"trap": "deadlock", "path": ["bells.ring"]}, {"trap": "cleanup", "path": ["bells.ring"]}, {"trap": "memory", "path": ["bells.ring"]}]"#, r#""task": {"bytes": "#, r#""states": "#]),
    // The frame of a function that is given from a variable comes from the heap.
    ("bells", &["facts", "bells.kept"], &[r#"{"effect": "alloc", "path": ["bells.kept"]}"#, r#"{"trap": "memory", "path": ["bells.kept"]}"#]),
    ("shop", &["facts", "shop.half"], &[r#""task": null"#]),
    // Items on every core, and atomics that keep those cores waiting for each other.
    ("cores", &["facts", "cores.scale"], &[r#"{"effect": "par", "path": ["cores.scale"]}"#, r#""cores": true}"#, r#"{"text": "for mut x in part { x *= k }", "nth": 1, "width": "#, r#""stack": {"bytes": "#]),
    ("cores", &["facts", "cores.near"], &[r#""cores": true, "warning": "these atomics lie side by side"#, r#"{"trap": "index", "path": ["cores.near"]}"#, r#"{"effect": "par", "path": ["cores.near"]}"#]),
    ("cores", &["facts", "cores.apart"], &[r#""cores": true}"#]),
    ("cores", &["facts", "cores.waits"], &[r#"{"effect": "par", "path": ["cores.waits"]}"#, r#"{"effect": "alloc", "path": ["cores.waits"]}"#, r#""cores": true}"#, r#"{"trap": "deadlock", "path": ["cores.waits"]}"#]),
    ("cores", &["facts", "cores.whole"], &[r#"{"effect": "par", "path": ["cores.whole", "cores.scale"]}"#, r#"{"trap": "memory", "path": ["cores.whole", "vec.new"]}"#]),
    // What lies in another file is named by its import, whoever asks.
    ("../run/modules/modules", &["context", "geo.shapes.total"], &[r#"{"def": "geo.shapes.shape.area", "text": "fn area(s: self) -> i64"}"#, r#""callers": [{"def": "modules.main""#]),
    ("../run/modules/modules", &["context", "modules.read"], &[r#"{"def": "jobs.err", "text": "pub type err = enum { bad(string), worse }"}"#, r#"{"def": "modules.err", "text": "type err = enum { bad(i64), odd }"}"#]),
    ("../run/modules/modules", &["facts", "geo.shapes.show for square.show"], &[r#"{"trap": "overflow", "path": ["geo.shapes.show for square.show", "geo.shapes.shape for square.area"]}"#]),
    ("../run/modules/modules", &["facts", "total"], &[r#"its full name is `geo.shapes.total`"#]),
    ("../run/module_opens/module_opens", &["facts", "module_opens.main"], &[r#"{"trap": "contract", "path": ["module_opens.main", "ring.add"]}"#, r#"{"trap": "in `f`, a `fnptr`", "path": ["module_opens.main", "module_opens.run"]}"#]),
    ("../run/module_opens/module_opens", &["context", "jobs.job"], &[r#""callers": [{"def": "module_opens.main", "text": "let b = dyn[jobs.job]"#, r#"{"def": "module_opens.jobs.job for row.done""#]),
    ("../run/module_opens/module_opens", &["context", "jobs.twice"], &[r#"{"def": "jobs.table", "text": "pub const table"#, r#"{"def": "module_opens.main", "text": "let twice"#]),
    ("shop", &["context", "shop.pricing"], &[r#""callers": [{"def": "shop.pricing for flat.price""#]),
    ("shop", &["context", "shop.limit"], &[r#"{"def": "shop.share", "text": "requires of > 0 and of < limit"}"#]),
    // What there is no room for is named.
    ("shop", &["context", "shop.sell", "--budget", "200"], &[r#""types": [{"def": "shop.item""#, r#""omitted": ["shop.shop_err", "shop.test \"a sale\"", "shop.test \"all sales\""]"#]),
    ("shop", &["context", "shop.gone"], &[r#""why": "there is not exactly one `shop.gone` here"#]),
    // A text runs the `show` of what is in it, however deep.
    ("labels", &["context", "labels.label"], &[r#"{"def": "labels.show for price.show", "text": "fn show(x: price, out: mut string) needs { alloc }"}"#]),
    ("labels", &["context", "labels.show for price.show"], &[r#"{"def": "show.show", "text": "fn show(x: self, out: mut string) needs { alloc }"}"#, r#""callers": [{"def": "labels.label""#]),
    ("labels", &["facts", "labels.label"], &[r#"{"trap": "overflow", "path": ["labels.label", "labels.show for price.show"]}"#]),
    ("labels", &["facts", "labels.any_label"], &[r#"{"trap": "in how a `t` is shown", "path": ["labels.any_label"]}"#]),
    // A wrong body still has a context. Nothing ran, so there are no examples.
    ("broken", &["context", "broken.half"], &[r#""checked": false"#, r#""uses": [{"def": "broken.one", "text": "fn one() -> i64"}]"#, r#""examples": []"#, r#""callers": [{"def": "broken.test \"half\"""#]),
];

#[test]
fn questions_are_answered() {
    let wrong = ASKED.iter().filter_map(|(program, question, parts)| {
        let run = Command::new(env!("CARGO_BIN_EXE_wave")).arg(question[0]).arg(wave(&format!("tests/ask/{program}"))).args(&question[1..]).output().unwrap();
        let text = String::from_utf8(run.stdout).unwrap();
        let answer = Json::read(&text);
        let right = answer.is_some_and(|a| a.get("why").is_none() == run.status.success());
        let missing: Vec<_> = parts.iter().filter(|p| !text.contains(**p)).collect();
        (!right || !missing.is_empty()).then(|| format!("{question:?} does not say {missing:?}:\n{text}{}", String::from_utf8_lossy(&run.stderr)))
    });
    report(wrong.collect());
}

/// How each function of `tests/ask/traps.wave` may trap itself: every kind there is, and every library function that traps.
const TRAPPING: &[(&str, &[(&str, &str)])] = &[
    ("core_abs", &[("overflow", "abs(x)")]),
    ("vec_pop", &[("length", "pop(mut v)")]),
    ("vec_insert_at", &[("index", "insert_at(mut v, i, 1)")]),
    ("vec_remove_at", &[("index", "remove_at(mut v, i)")]),
    ("slice_swap", &[("index", "swap(mut v, i, 0)")]),
    ("slice_lift", &[("index", "lift(mut v, i)")]),
    ("slice_pull", &[("index", "lift(mut v, 0)"), ("index", "pull(mut free, i)")]),
    ("slice_sum", &[("overflow", "sum(v)")]),
    ("slice_dot", &[("length", "dot(v, w)"), ("overflow", "dot(v, w)")]),
    ("slice_pair", &[("overlap", "pair(mut v, i, 1)"), ("index", "pair(mut v, i, 1)")]),
    ("slice_split", &[("index", "split(mut v, i)"), ("index", "a[0]"), ("index", "b[0]")]),
    ("slice_chunks", &[("length", "chunks(mut v, n)")]),
    ("str_split", &[("length", "split(s, by)")]),
    ("str_replace_all", &[("length", "replace_all(s, old, \"\")")]),
    ("buf_new", &[("length", "buf.new[i64](n)")]),
    ("buf_push", &[("length", "push(mut b, 1)")]),
    ("buf_pop", &[("length", "pop(mut b)")]),
    ("buf_swap", &[("index", "swap(mut b, i, 0)")]),
    ("buf_pair", &[("overlap", "pair(mut b, i, 1)"), ("index", "pair(mut b, i, 1)")]),
    ("ring_new", &[("length", "ringbuf.new[i64](n)")]),
    ("ring_push_back", &[("length", "push_back(mut r, 1)")]),
    ("ring_push_front", &[("length", "push_front(mut r, 1)")]),
    ("ring_pop_back", &[("length", "pop_back(mut r)")]),
    ("ring_pop_front", &[("length", "pop_front(mut r)")]),
    ("ring_index", &[("index", "r[i]")]),
    ("store_add", &[("length", "add(mut s, row(n: 1))")]),
    ("pool_add", &[("length", "add(mut p, row(n: 1))")]),
    ("pool_remove", &[("stale", "remove(mut p, h)")]),
    // With an `else`, the same element twice is no trap.
    ("pool_pair", &[("stale", "pair(mut p, h, g)")]),
    ("simd_load", &[("index", "simd.load(v, at)")]),
    ("rand_range", &[("length", "rand.range(mut r, 0, to)")]),
    ("rand_secret_range", &[("length", "rand.secret_range(0, to)")]),
    ("rand_secret_bytes", &[("length", "rand.secret_bytes(n)")]),
    ("proc_run", &[("length", "proc.run(c)"), ("cleanup", "proc.run(c)")]),
    ("proc_start", &[("length", "proc.start(c)"), ("cleanup", "proc.start(c)")]),
    ("proc_read", &[("cleanup", "proc.read(mut c)")]),
    ("proc_wait", &[("cleanup", "proc.wait(move c)")]),
    ("proc_stop", &[("cleanup", "proc.stop(move c)")]),
    ("proc_asked", &[("cleanup", "proc.asked()")]),
    ("fractions", &[("length", "dot(a, b)")]),
    ("own", &[("assertion", "assert a != 3"), ("shift", "a << by"), ("conversion", "i32(a)"), ("overflow", "a / by + n"), ("division", "a / by"), ("index", "v[a]"), ("stale", "p[h]")]),
];

#[test]
fn every_kind_of_trap_is_listed() {
    all_of(TRAPPING, |(name, want)| {
        let run = Command::new(env!("CARGO_BIN_EXE_wave")).arg("facts").arg(wave("tests/ask/traps")).arg(format!("traps.{name}")).output().unwrap();
        let answer = String::from_utf8(run.stdout).unwrap();
        let want = list(want.iter().map(|(trap, at)| map([("trap", text(*trap)), ("text", text(*at)), ("nth", list([Json::Int(1)]))])));
        (Json::read(&answer).unwrap().get("checks") != Some(&want)).then(|| format!("{name}: {answer}{}", String::from_utf8_lossy(&run.stderr)))
    });
}

/// An agent sees a definition, changes it with the hashes it was shown, and needs nothing else.
#[test]
fn a_context_is_enough_for_an_edit() {
    let path = copy(&wave("tests/ask/shop"), "context");
    let (_, seen) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("context").arg(&path).arg("shop.half"));
    let seen = Json::read(&seen).unwrap();
    let op = map([("op", text("replace_body")), ("def", text("shop.half")), ("expect", text(seen.str("hash").unwrap())), ("text", text("n / 2"))]);
    let reply = edit(&path, &map([("base", text(seen.str("base").unwrap())), ("ops", list([op]))]).to_string());
    assert_eq!(reply.get("done"), Some(&Json::Bool(true)), "{reply}");
}

/// `tools/parse.py` was written separately from the same grammar.
#[test]
fn both_parsers_agree() {
    let all: Vec<PathBuf> = GOOD.iter().copied().chain(["tests/reject", "tests/unbuilt"]).flat_map(programs).collect();
    all_of(&all, |p| {
        let (python, said) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tools/parse.py")).args(files(p)));
        let (_, text) = check(p);
        (python == text.contains(": E0002 ")).then(|| format!("{}: python: {said} rust: {text}", p.display()))
    });
}

/// What is chosen among functions is judged alike whichever side is written first, and whatever chooses. `@` stands for the
/// choice, and an empty code for a program that is right.
#[test]
fn the_order_of_functions_says_nothing() {
    const HEAD: &str = r#"import term
type no = enum { bad }
type kept = struct { f: fnptr(i64) needs {} }
fn quiet(x: i64) needs {} { _ = x }
fn loud(x: i64) needs { io.term } { if x > 0 { term.print("x") } }
fn odd(x: i64) fails no needs {} { if x > 5 { fail bad } }
fn run(g: fn(i64) needs {}) needs {} { g(1) }
fn once(g: move fn(i64) needs {}) needs {} { g(1) }
fn task(g: move fn() needs {}) needs {} { g() }
fn far(g: fnptr(i64) needs {}) needs {} { g(1) }
fn open(g: fn(i64)) fails g needs { g } { try g(1) }
fn same[t](x: move t) -> t needs {} { x }
fn pick[t](n: i64, a: t, b: t) -> t needs { alloc } { if n > 0 { copy a } else { copy b } }
fn slow(x: i64) needs { suspend } { if x < 0 { await slow_too() } }
fn slow_too() needs { suspend } {
    let s = signal.new()
    notify(s)
    await wait(s)
}
fn roomy(g: fn(i64) needs { suspend, alloc }) needs { suspend, alloc } { await box g(1) }
fn tight(g: fn(i64) needs { suspend }) needs { suspend } { await g(1) }
extern "c" fn on_number(f: fnptr(i64)) needs { ffi }
fn at(xs: slice[i64], i: i64) -> i64? from xs needs {} { if i < len(xs) { some(xs[i]) } else { none } }
"#;
    const CHOICES: &[&str] = &[
        "if n > 0 { A } else { B }", "if n > 1 { A } else if n > 0 { B } else { A }", "match n { 1 => A, _ => B }", "match n { 1 => A, 2 => A, _ => B }",
        "with y = at(xs, n) {\n_ = y\nA\n} else { B }",
    ];
    const Q: &str = "n: i64, xs: slice[i64], q: fn(i64) needs {}";
    const M: &str = "n: i64, xs: slice[i64], m: mut fn(i64) needs {}";
    const W: &str = "n: i64, xs: slice[i64], q: fn(i64) needs { suspend }";
    // The parameters, the two sides, the code, and the function from its signature on.
    const ROWS: &[(&str, [&str; 2], &str, &str)] = &[
        (Q, ["quiet", "q"], "", " needs {} {\nlet g = @\ng(n)\nrun(g)\nrun(@)\nopen(@)\n}"),
        (Q, ["loud", "q"], "", " needs { io.term } {\nlet g = @\ng(n)\nopen(g)\nopen(@)\n}"),
        (Q, ["odd", "q"], "", " fails no needs {} {\nlet g = @\ntry g(n)\ntry open(@)\n}"),
        (M, ["quiet", "m"], "", " needs {} {\nlet g = @\ng(n)\n}"),
        // More than a type allows, or than the function around it says.
        (Q, ["loud", "q"], "E0503", " needs {} { run(@) }"),
        (Q, ["loud", "q"], "E0503", " needs {} {\nlet g = @\nrun(g)\n}"),
        (Q, ["loud", "q"], "E0503", " needs {} {\nlet g: fn(i64) needs {} = @\ng(n)\n}"),
        (Q, ["loud", "q"], "E0502", " needs {} {\nlet g = @\ng(n)\n}"),
        (Q, ["odd", "q"], "E0122", " needs {} { run(@) }"),
        (Q, ["odd", "q"], "E0122", " needs {} {\nlet g = @\nrun(g)\n}"),
        (Q, ["odd", "q"], "E0119", " fails no needs {} {\nlet g = @\ng(n)\n}"),
        // What a parameter leaves open is decided by what is given, also through generic calls.
        (Q, ["same(quiet)", "q"], "", " needs {} { open(@) }"),
        (Q, ["same(same(quiet))", "quiet"], "", " needs {} { open(@) }"),
        (Q, ["same(loud)", "q"], "E0502", " needs {} { open(@) }"),
        (Q, ["same(same(loud))", "quiet"], "E0502", " needs {} { open(@) }"),
        (Q, ["same(odd)", "q"], "E0119", " fails no needs {} { open(@) }"),
        (Q, ["same(same(odd))", "quiet"], "E0119", " fails no needs {} { open(@) }"),
        // A type that is written out allows more than the function does, and never says that it does more or less.
        (Q, ["same(quiet)", "q"], "", " needs { io.term } {\nlet g: fn(i64) needs { io.term } = @\ng(n)\n}"),
        (Q, ["same(same(quiet))", "loud"], "", " needs { io.term } {\nlet g: fn(i64) needs { io.term } = @\ng(n)\n}"),
        (Q, ["pick(n, quiet, loud)", "q"], "", " needs { io.term, alloc } {\nlet g: fn(i64) needs { io.term } = @\ng(n)\nopen(@)\n}"),
        (Q, ["pick(n, quiet, loud)", "loud"], "", " needs { io.term, alloc } {\nlet g: fnptr(i64) needs { io.term } = @\ng(n)\n}"),
        (Q, ["same(loud)", "q"], "E0503", " needs { io.term } {\nlet g: fn(i64) needs {} = @\ng(n)\n}"),
        (Q, ["same(same(odd))", "q"], "E0122", " needs { io.term } {\nlet g: fn(i64) needs { io.term } = @\ng(n)\n}"),
        (Q, ["pick(n, quiet, loud)", "q"], "E0503", " needs { alloc } { run(@) }"),
        (Q, ["pick(n, loud, quiet)", "q"], "E0502", " needs { alloc } { open(@) }"),
        (Q, ["pick(n, quiet, odd)", "q"], "E0119", " fails no needs { alloc } { open(@) }"),
        (Q, ["same[fnptr(i64) needs { io.term }](quiet)", "loud"], "", " needs { io.term } {\nlet g: fn(i64) needs { io.term } = @\ng(n)\n}"),
        (Q, ["same[fnptr(i64) needs {}](loud)", "loud"], "E0503", " needs { io.term } { open(@) }"),
        // Where only an `fnptr` may go, or what holds nothing.
        (Q, ["quiet", "q"], "E0110", " needs {} { far(@) }"),
        (Q, ["quiet", "q"], "E0110", " needs {} {\nlet g = @\nfar(g)\n}"),
        (Q, ["quiet", "q"], "E0110", " -> fnptr(i64) needs {} needs {} { @ }"),
        (Q, ["quiet", "q"], "E0110", " -> fnptr(i64) needs {} needs {} {\nlet g = @\ng\n}"),
        (Q, ["quiet", "q"], "E0110", " needs {} {\nlet k = kept(f: @)\nk.f(n)\n}"),
        (Q, ["quiet", "q"], "E0110", " needs { ffi } { on_number(@) }"),
        (Q, ["quiet", "q"], "E0201", " needs {} {\nlet g = @\ntask(fn[move g]() { g(1) })\n}"),
        // What changes something is called by one at a time, and not where others only read.
        (M, ["quiet", "m"], "E0110", " needs {} { run(@) }"),
        (M, ["quiet", "m"], "E0110", " needs {} {\nlet g = @\nrun(g)\n}"),
        (M, ["quiet", "m"], "E0312", " needs {} {\nlet g = @\nm(n)\ng(n)\n}"),
        (M, ["quiet", "m"], "E0710", " needs { par } {\nlet g = @\npar for i in 0..n { g(i) }\n}"),
        // One that waits has no room for its frame once it is chosen, so it comes from the heap.
        ("n: i64, xs: slice[i64], q: fn(i64) needs { suspend, alloc }", ["slow", "q"], "", " needs { suspend, alloc } {\nlet g = @\nawait box g(n)\nawait roomy(@)\n}"),
        (W, ["slow", "q"], "E0503", " needs { suspend } { await tight(@) }"),
        (W, ["slow", "q"], "", " needs { suspend, alloc } {\nlet g: fn(i64) needs { suspend, alloc } = @\nawait box g(n)\n}"),
        (W, ["same(slow)", "q"], "", " needs { suspend, alloc } {\nlet g: fn(i64) needs { suspend, alloc } = @\nawait roomy(g)\n}"),
        (W, ["slow", "q"], "E0503", " needs { suspend, alloc } {\nlet g: fn(i64) needs { suspend } = @\nawait box g(n)\n}"),
        (W, ["slow", "q"], "E0503", " needs { suspend, alloc } {\nlet g = @\nawait box g(n)\n}"),
        // A closure holds what it captures as long as the choice is there.
        ("n: i64, xs: slice[i64]", ["quiet", "fn(x: i64) { _ = x + k }"], "E0312", " needs {} {\nvar k = n\nlet g: fn(i64) needs {} = @\nk = 2\ng(n)\n}"),
        ("n: i64, xs: slice[i64], q: move fn(i64) needs {}", ["quiet", "move q"], "E0207", " needs {} { once(@) }"),
    ];
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("sides");
    std::fs::create_dir_all(&dir).unwrap();
    let one = |(r, c): (usize, usize)| [0, 1].map(|first| (r, c, first));
    let all: Vec<_> = (0..ROWS.len()).flat_map(|r| (0..CHOICES.len()).map(move |c| (r, c))).flat_map(one).collect();
    all_of(&all, |&(r, c, first)| {
        let (params, sides, code, rest) = ROWS[r];
        let choice = CHOICES[c].replace('A', sides[first]).replace('B', sides[1 - first]);
        let path = dir.join(format!("s{r}_{c}_{first}.wave"));
        std::fs::write(&path, format!("{HEAD}fn chosen({params}){}\n", rest.replace('@', &choice))).unwrap();
        let (_, text) = check(&path);
        let codes: Vec<&str> = text.lines().filter(|l| !l.starts_with(' ')).filter_map(|l| l.split(' ').nth(1)).filter(|w| w.starts_with('E')).collect();
        let right = if code.is_empty() { codes.is_empty() } else { codes.contains(&code) };
        (!right).then(|| format!("{choice}{rest}: wanted `{code}`, got {codes:?}: {text}"))
    });
}

/// Both parsers refuse each character that nobody sees, wherever it stands, and none is printed. Its neighbours are fine.
#[test]
fn what_nobody_sees_is_refused_by_number() {
    const RANGES: &[(u32, u32)] = &[
        (0xAD, 0xAD), (0x61C, 0x61C), (0x180E, 0x180E), (0x200B, 0x200B), (0x200E, 0x200F), (0x202A, 0x202E), (0x2060, 0x2064), (0x2066, 0x206F),
        (0xFEFF, 0xFEFF), (0xFFF9, 0xFFFB), (0xE0000, 0xE007F), (0xE0100, 0xE01EF),
    ];
    const FINE: &[u32] = &[0xAE, 0xE9, 0x200C, 0x200D, 0x2010, 0x2029, 0x202F, 0x2070, 0xFE00, 0xFE0F, 0xFFFD, 0x1F600];
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("unseen");
    std::fs::create_dir_all(&dir).unwrap();
    let ends = RANGES.iter().flat_map(|r| [(r.0, true), (r.1, true)]).chain(FINE.iter().map(|c| (*c, false)));
    let places = [("comment", "// a@b\nfn main() needs {} { }\n"), ("text", "fn main() needs {} { _ = \"a@b\" }\n"), ("raw", "fn main() needs {} { _ = r#\"a@b\"# }\n"), ("name", "fn a@b() needs {} { }\n")];
    // A range of one sign ends where it begins, and two rows must not write one file.
    let all: std::collections::BTreeSet<_> = ends.flat_map(|(c, bad)| places.map(|(place, text)| (c, bad || place == "name", place, text))).collect();
    all_of(&all.into_iter().collect::<Vec<_>>(), |(c, bad, place, text)| {
        let (path, sign) = (dir.join(format!("{place}_{c:x}.wave")), char::from_u32(*c).unwrap());
        std::fs::write(&path, text.replace('@', &sign.to_string())).unwrap();
        let (python, _) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tools/parse.py")).arg(&path));
        let (ok, said) = check(&path);
        let (_, json) = output(Command::new(env!("CARGO_BIN_EXE_wave")).args(["check", "--json"]).arg(&path));
        let hidden = !RANGES.iter().any(|r| (r.0..=r.1).contains(c)) || said.contains(&format!("U+{c:04X}")) && !(said + &json).contains(sign);
        (ok == *bad || python == *bad || !hidden).then(|| format!("{place} with U+{c:04X}: {json}"))
    });
}

/// Files in a circle are found and read in another order when their imports change places, and any of them can be the
/// first one. Neither changes anything.
#[test]
fn the_order_of_files_says_nothing() {
    const FILES: &[&str] = &["circle_root", "walk", "shapes"];
    let from = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/run/circle_root");
    let wave = |how: &str, path: &Path| output(Command::new(env!("CARGO_BIN_EXE_wave")).arg(how).arg(path));
    let want = wave("run", &from.join("circle_root.wave"));
    assert!(want.0, "{}", want.1);
    // Blank lines part the imports from the definitions, and these from each other.
    let turned = |text: &str, imports: bool, items: bool| {
        let (top, rest) = text.split_once("\n\n").unwrap();
        let mut top: Vec<&str> = top.lines().collect();
        let mut rest: Vec<&str> = rest.trim_end().split("\n\n").collect();
        if imports {
            top.reverse();
        }
        if items {
            rest.reverse();
        }
        format!("{}\n\n{}\n", top.join("\n"), rest.join("\n\n"))
    };
    let wrong = [(true, false), (false, true), (true, true)].into_iter().flat_map(|(imports, items)| {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("order_of_files/{imports}-{items}"));
        std::fs::create_dir_all(&dir).unwrap();
        for f in FILES {
            let text = std::fs::read_to_string(from.join(f).with_extension("wave")).unwrap();
            std::fs::write(dir.join(f).with_extension("wave"), turned(&text, imports, items)).unwrap();
        }
        let got = wave("run", &dir.join("circle_root.wave"));
        let alone = FILES.iter().map(|f| (f, wave("check", &dir.join(f).with_extension("wave")))).filter(|(_, got)| !got.0).map(|(f, got)| format!("{f}: {}", got.1));
        alone.chain((got != want).then(|| format!("{imports} {items}: {}", got.1))).collect::<Vec<_>>()
    });
    report(wrong.collect());
}

/// Every error code that the source can report.
fn codes() -> Vec<String> {
    let files = ["src", "src/check", "src/interp"].into_iter().flat_map(|d| std::fs::read_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join(d)).unwrap());
    let source: String = files.map(|f| f.unwrap().path()).filter(|p| p.is_file()).map(|p| std::fs::read_to_string(p).unwrap()).collect();
    let numbers = source.split("\"E").skip(1).filter_map(|s| s.split('"').next()).filter(|c| c.len() == 4 && c.bytes().all(|b| b.is_ascii_digit()));
    let mut codes: Vec<String> = numbers.map(|n| format!("E{n}")).collect();
    codes.sort();
    codes.dedup();
    codes
}

/// The code or word in the first line of each program: `// CODE why`.
fn first_words(dir: &str) -> Vec<String> {
    programs(dir).into_iter().map(|p| std::fs::read_to_string(p).unwrap().split_whitespace().nth(1).unwrap().to_string()).collect()
}

/// An error code nobody can trigger is either untested or dead.
#[test]
fn every_code_has_a_bad_program() {
    let tested = [first_words("tests/reject"), c::codes(), packages::codes()].concat();
    report(codes().into_iter().filter(|c| !tested.contains(c)).map(|c| format!("{c} has no program in tests/reject")).collect());
}

/// The accepted program lies in `tests/explain`, and the refused one comes from the tests of that code.
#[test]
fn every_code_is_explained() {
    let remarks = first_words("tests/remark").into_iter().filter(|w| w != "nothing");
    let options = OPTIONS.iter().flat_map(|o| o.3).map(|w| w.to_string());
    let accepted: Vec<PathBuf> = programs("tests/explain").into_iter().chain(c::listed("tests/explain", "toml")).chain(packages::explained()).collect();
    let wrong = codes().into_iter().chain(remarks).chain(options).filter_map(|c| {
        let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).args(["explain", &c]));
        let shown = !c.starts_with('E') || ["//", "#"].iter().any(|mark| text.contains(&format!("\n{mark} {c} "))) && accepted.iter().find(|p| p.file_stem().unwrap() == &*c || p.ends_with(format!("{c}/wave.toml"))).is_some_and(|p| files(p).iter().all(|f| text.contains(&std::fs::read_to_string(f).unwrap())));
        (!ok || !shown).then(|| format!("{c}: {text}"))
    });
    report(wrong.collect());
}

/// Every function of a module is shown as it is declared, and so is each type that has its name in front.
#[test]
fn every_module_is_explained() {
    let library = std::fs::read_to_string("src/std.wave").unwrap();
    let wrong = library.split("\ninterface ").skip(1).filter_map(|m| {
        let (name, rest) = m.split_once(" {\n").unwrap();
        let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).args(["explain", name]));
        let types = library.lines().filter(|l| l.starts_with(&format!("type {name}.")));
        let missing = rest.split_once("\n}").unwrap().0.lines().chain(types).find(|l| !text.lines().any(|t| t == *l));
        (!ok || missing.is_some()).then(|| format!("{name} lacks {missing:?}: {text}"))
    });
    report(wrong.collect());
    let wrong = programs("src/std").into_iter().filter_map(|p| {
        let name = p.file_stem().unwrap().to_str().unwrap();
        let (_, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).args(["explain", name]));
        let own = std::fs::read_to_string(&p).unwrap();
        // A body on the same line begins behind the clause, or at the first brace where there is none.
        let head = |l: &str| match l.split_once("} { ") {
            Some((head, _)) => l[..head.len() + 1].to_string(),
            None if l.contains("needs {") => l.trim_end_matches([' ', '{']).to_string(),
            None => l.split(" { ").next().unwrap().trim_end_matches([' ', '{']).to_string(),
        };
        let mut heads = own.lines().filter(|l| l.starts_with("pub ")).map(head);
        heads.find(|l| !text.contains(l.as_str())).map(|l| format!("{name} lacks {l}: {text}"))
    });
    report(wrong.collect());
}

/// Options, a program under `tests/options`, whether it passes, and the code of each remark in order.
const OPTIONS: &[(&[&str], &str, bool, &[&str])] = &[
    (&[], "clamp", true, &[]),
    (&["--mutate"], "clamp", true, &["unspecified", "notices", "notices", "notices", "survived", "survived"]),
    (&["--fuzz"], "clamp", false, &["E0614"]),
    (&["--fuzz", "--seed", "7"], "clamp", false, &["E0614"]),
    (&[], "order", true, &[]),
    (&["--seed", "0"], "order", true, &[]),
    (&["--seed", "3"], "order", false, &["E0613"]),
    // Two items that read and store in separate steps.
    (&[], "lost", true, &[]),
    (&["--seed", "3"], "lost", false, &["E0613"]),
    (&[], "turns", true, &[]),
    (&["--seed", "3"], "turns", false, &["E0613"]),
    (&["--mutate"], "unreached", true, &["untested", "untested"]),
    (&["--fuzz"], "unreached", true, &["untested", "untested"]),
];

#[test]
fn options_report_what_they_should() {
    let wrong = OPTIONS.iter().filter_map(|(options, program, passes, words)| {
        let path = format!("{}/tests/options/{program}.wave", env!("CARGO_MANIFEST_DIR"));
        let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("check").args(*options).arg(path));
        let said: Vec<&str> = text.lines().filter(|l| !l.starts_with(' ')).filter_map(|l| l.split(' ').nth(1)).collect();
        (ok != *passes || said != *words).then(|| format!("{options:?} {program}: {text}"))
    });
    report(wrong.collect());
}

#[test]
fn what_dbg_says_comes_in_order() {
    let (ok, text) = check(&wave("tests/options/said"));
    let said: Vec<&str> = text.lines().filter_map(|l| l.split(' ').nth(1)).collect();
    assert!(ok && said == ["60000", "3", "50000", "1"], "{text}");
}

const PAGES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/examples/pages/templates");
const PAGE_VALUES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/examples/pages/values.json");
const HELLO: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/hello.txt");

const JOURNAL: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/journal.txt");

const SIZES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/sizes.txt");

const PEOPLE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/people.json");

/// Program, arguments, what it prints, and its exit code.
const RUNS: &[(&str, &[&str], &str, i32)] = &[
    ("tests/run/embedded/embedded", &[], "47 256 32640\nline \"two\"? $x .include\nabout and about\npage: about\n0 0\n300 ab\n", 0),
    ("tests/run/unchanging_functions", &[], "12 12 46 46 18 18 79\n12 46\n18 12 46\n18 12 58\n8 4 8 8 8\n-8 -1 -1 -8 -1\n10 15 10\n18 18\n", 0),
    ("tests/run/named_assigned", &[], "loud\nloud\nloud\nsays\n", 0),
    ("tests/run/mut_fn_in_a_variable", &[], "3\n2\n5\n6\n11\n", 0),
    ("tests/run/lifted", &[], "break 8 20134\nreturn 0 12034\nfail -1 12034\ncontinue 8 23014\nonce 7 12304\nall 8 23014\ntrue 0321\n2031 210\ntrue 0231\nfalse 2301\n", 0),
    ("tests/run/cancel_traps", &["none"], "2\n3\nwent on with 3 and 0\n", 0),
    ("tests/run/held_views", &[], "11 5 11 11 0 5\n11 11\n11\n11\nemporary number 12345\n", 0),
    ("tests/run/invariants", &[], "2\n-4 true\n-1\n1\ntrue\n1\n-1 -1\n", 0),
    ("tests/run/pushed_in_loops", &[], "8353760180455363601 1197 -4427348674755936910\nboth 206 79402681585151559 -100 2\n20: 21, a text that is long enough for the heap 20\n[250, 251, 252, 253, 254]\nfits: 200000\n", 0),
    ("tests/run/place_in_loop", &[], "218 [\"0a\", \"1b\"]\n[0, 6, 14, 24]\n0: [0, 6, 14]\n1: [24]\n0 one\n2 three\n0 0 998001 332833500\nodd at 2\n[1.0, 3.5, 8.0]\n[0, 6, 214, 324]\n", 0),
    ("tests/run/place_in_loop", &["x"], "218 [\"0a\", \"1b\"]\n[0, 6, 14, 24]\n0: [0, 6, 14]\n1: [24]\n0 one\n2 three\n0 0 998001 332833500\nodd at 2\n[1.0, 3.5, 8.0]\n[0, 6, 214, 324]\n", 101),
    ("tests/run/from_path", &[], "b abcdef ab 1 4\nboxed boxed abcdef 2\none end 7 other\n9 10 [\"x\", \"y!\"]\nfound b\nw changed 3\n", 0),
    ("tests/run/const_texts", &[], "0 if\n1 else\n2 for\nfor else 3 2 else c\nm\nx 2 y x\nq\nsome(\"m\") pair(a: \"x\", b: 2) [\"if\", \"else\", \"for\"]\nfor true true\n", 0),
    ("tests/run/free_words", &[], "12 3 3\nall(any: 12, test: 2, within: 3) 17 3\n[17, 17] true true\n", 0),
    ("tests/run/else_option", &[], "ann\n42\nann\nmine\nmoved none\n10\n0 some(5)\n8\n", 0),
    ("tests/run/pattern_holds", &[], "2\n10\n200\n1100\n5\n67\n7\n8\n11\n12\n27\n15\n21\n", 0),
    ("tests/run/own_before_library", &[], "refused\nexhausted\nreached\nno name\ntrue\n", 0),
    ("tests/run/asked_by_flags", &["a"], "false false 4 lines\nnone a none []\n", 0),
    ("tests/run/asked_by_flags", &["-ij7", "a", "b", "c", "--out=x", "d"], "true false 7 lines\nsome(\"x\") a some(\"b\") [\"c\", \"d\"]\n", 0),
    ("tests/run/asked_by_flags", &["--version"], "find 1.2\n", 0),
    ("tests/run/asked_by_flags", &["--jbs", "3"], "", 2),
    ("tests/run/asked_by_flags", &["odd"], "", 2),
    ("tests/run/asked_by_flags", &["doubled"], "", 101),
    ("tests/run/asked_by_flags", &["misspelt"], "", 101),
    ("tests/run/asked_by_flags", &["other"], "", 101),
    ("tests/run/number_in_a_type", &[], "32 3 2 digest(bytes: [1, 2, 3])\n", 0),
    ("tests/run/array_from_fn", &[], "0 a name that lies on the heap, 0\n1 a name that lies on the heap, 1\n4 a name that lies on the heap, 2\nasked for 0\nasked for 1\nasked for 2\nno 2\nasked for 0\nno 0\nasked for 0\nasked for 1\nasked for 2\nasked for 3\na name that lies on the heap, 3\n[2, 4, 8, 16, 32, 64] [0, 3, 6, 9] 0\n[none, some(\"1\")]\n", 0),
    ("tests/run/append_moved", &[], "true\n0 a 0\n1 b 1\n2 d 0\n2\n", 0),
    ("tests/run/joined", &[], "560 true true\n12671 true true\n6 true\n[] [1, 2, 3]\n", 0),
    ("tests/run/sorted", &[], "40003 texts, true\ntrue true\ntrue true\ntrue\n6999 first\n", 0),
    ("tests/run/pieces", &[], "20000: -2124686.6758065904\n2858: -2124686.6758065904\n20: -2124686.6758065876\n1: -2124686.675806582\n1: -2124686.675806582\ntrue A NAME THAT LIES ON THE HEAP, 999\n50 pieces\n2999 first\n699 first\n[]\n", 0),
    ("tests/run/pieces", &["x"], "20000: -2124686.6758065904\n2858: -2124686.6758065904\n20: -2124686.6758065876\n1: -2124686.675806582\n1: -2124686.675806582\ntrue A NAME THAT LIES ON THE HEAP, 999\n50 pieces\n2999 first\n699 first\n[]\n", 101),
    ("tests/run/filled_elsewhere", &[], "2\n4\n8\n-1: 4 4 [7, 0] 8 item 7\n2: 0 1 1 5\n", 0),
    ("tests/run/never_below_zero", &[], "2 2 2 5 1 5 4 3 2 7 6\n", 0),
    ("tests/run/behind_the_loop", &[], "3 [1, 4, 7, 3, 9, 6] [0, 19, 15, 17] 9 6 12 5 12 4\n", 0),
    ("tests/run/behind_the_loop", &["x"], "3 [1, 4, 7, 3, 9, 6] [0, 19, 15, 17] 9 6 12 5 12 4\n", 101),
    ("tests/run/around_the_end", &[], "2682 0 0\none one 0\n", 0),
    ("tests/run/sixteen", &[], "3 2 1 0 16 16 16 16 16 15 14 13 12 11 10 \n16\n", 0),
    ("tests/run/queues", &[], "job(due: -6, name: \"rest\")\nrest, 5 left\ncook, 4 left\nread, 3 left\nwash, 2 left\nsleep, 1 left\neat, 0 left\n[\"f9\", \"f6\"] 9 b1!\nf3\nf0\nb1!\nb2\nb4\nb5\nb7\nb8\nb10\n0 1 2 -9-3-4-5-6-7-8\n", 0),
    ("tests/run/box_taken_apart", &[], "1 token 1\nl 0\n3 token 3\n5 token 4 of note\ntoken 0\ntoken 0\ntoken 1!\nno 2\n", 0),
    ("tests/run/limits_reached", &[], "5 1\n1e-45 3.4028235e38 5e-324 1.7976931348623157e308 0.0 0.0001 10 255 3\nnone\n", 0),
    ("tests/run/seen_characters", &[], "نمی\u{200c}خواهم 👩\u{200d}💻 ❤\u{fe0f}\nanother\n", 0),
    ("tests/run/par_errors", &[], "big 30\nsmall 40\nsmall 40\nbig(78)\n", 0),
    ("tests/run/par_for", &[], "0 256000\n10 17\n14984\nodd 201\n", 0),
    ("tests/run/modules/modules", &[], "point(x: 3, tag: \"own\")\nshapes.point(x: 4, y: 5)\nown bad 7\ntheir bad x\nbusy\nfine\n20 5 10\na point 3 their point 20\n20 8 true\na\nb\n2\n4 tree(value: 0, kids: [tree(value: 3, kids: []), tree(value: 1, kids: [])])\n6\nsq9\n", 0),
    ("tests/run/module_exports/module_exports", &[], "shrinks\n16.0 2.0 25.0\n", 0),
    ("tests/run/module_fields/module_fields", &[], "5 3 15 mine purse(cents: 15, label: \"mine\") 15\nsmall 5\n", 0),
    ("tests/run/module_names/module_names", &[], "point(x: 1) main.point(x: 2) printf.point(x: 3)\n2 40 600\n1 10 100\n2 11 101 1001\ntrue false true\n[main.point(x: 2)] [printf.point(x: 3)]\n2\n", 0),
    ("tests/run/module_methods/module_methods", &[], "5 8 16 100\n", 0),
    ("tests/run/module_opens/module_opens", &[], "1 one\n20 two\n23 21\n8 15\n6 4950\n4950\n700 801\n", 0),
    ("tests/tasks/par", &[], "1124750\n", 0),
    ("tests/tasks/isolates_ask", &[], "[\"word 0\", \"word 1\", \"word 2\"] 3 word word 28 6; [] 0 nothing word 0 0; gone(\"word -1\"); [\"word 0\", \"word 1\", \"word 2\", \"word 3\", \"word 4\"] 5 word word 124 10; \n0 times: 0, and 0 in all\n1 times: 0, and 1 in all\n1000 times: 499500, and 1001 in all\n45\n3\nno 4, closure 4, no 4\nkept 0, nothing for 1, kept 2\ntrapped, after 7\n-1\n3002\n3\n-2\n1 two: 2 <some(\"a\")>, 1  gone(\"1\")\n2\n8000000\nthe work ends, with asked\ntimed_out\nthe function ends, with a asked\nthe work ends, with asked\ntimed_out\nthe function ends, with a asked\nthe work has an answer to a asked\nthe work ends, with asked\ntimed_out\nthe function ends, with a asked\nthe work has an answer to a asked\nthe work ends, with asked\nin time\n", 0),
    ("tests/tasks/isolates_generic", &[], "a-1-234 after 4\n[3, 5] [\"9\", \"16\"]\n7 seven\n", 0),
    ("tests/tasks/polls", &[], "empty\ntrue false\nitem one\nitem two\nitem three\nempty\nitem last\nover\n[0, 1, 2]\n[3, 4, 5]\n[6]\n6\n", 0),
    ("tests/tasks/for_await", &[], "a\nb\nsome(\"long\") [\"d\"] []\n144\ngot 0\ngot 1\ngot 2\n10 -1\nin a box\n", 0),
    ("tests/run/list_literals", &[], "[\"a3\", \"b3\", \"c\"] [\"even 2\", \"even 4\"] [\"odd(5)\"]\n[[1, 2], [9], [3]] true leaf\n1\n2\n3 s 0\n", 0),
    ("tests/run/list_literals_open", &[], "", 0),
    ("tests/run/bytes_as_text", &[], "0..0 [] 0\n0..1 [ ] 1\n0..2 [ h] 2\n0..4 [ hé] 4\n0..7 [ hé€] 7\n0..11 [ hé€😀] 11\n0..12 [ hé€😀 ] 12\n1..1 [] 0\n1..2 [h] 1\n1..4 [hé] 3\n1..7 [hé€] 6\n1..11 [hé€😀] 10\n1..12 [hé€😀 ] 11\n2..2 [] 0\n2..4 [é] 2\n2..7 [é€] 5\n2..11 [é€😀] 9\n2..12 [é€😀 ] 10\n3..3 [] 0\n4..4 [] 0\n4..7 [€] 3\n4..11 [€😀] 7\n4..12 [€😀 ] 8\n5..5 [] 0\n6..6 [] 0\n7..7 [] 0\n7..11 [😀] 4\n7..12 [😀 ] 5\n8..8 [] 0\n9..9 [] 0\n10..10 [] 0\n11..11 [] 0\n11..12 [ ] 1\nnone\nnone\nnone\nnone\nas it is none € [] 1\n[\"page\", \"pAge\", \"pABe\"]\na blob\n", 0),
    ("tests/run/part_changed", &[], "17 72 7\n77 7 9\n[0, 7, 9, 3, 4, 5]\n", 0),
    ("tests/run/room_handed_over", &[], "none 0 1 last last\nitem 0 1 1 last last\nitem 4 5 5 item 0 last\nitem 39 40 40 item 0 last\nitem 199 200 200 item 0 last\n[0, 1]\n3 [\"d\"]\n0 [\"n0\", \"n1\", \"n2\"] true\n0 [\"n0\", \"n1\", \"n2\"] true\n0 [\"n0\", \"n1\", \"n2\"] true\ntoken 1\ntoken 2\ntoken 3\n", 0),
    ("tests/run/swap_places", &[], "[\"b\", \"c\"] [\"a\"] [8, 7, 4, 1]\ntoken 2\ntoken 1\n[[\"4\", \"2\"], [\"3\", \"1\"]]\n", 0),
    ("tests/run/errors_in_order/errors_in_order", &[], "0 0 false\n0 1 true\n0 2 true\n1 0 false\n1 1 false\n1 2 true\n2 0 false\n2 1 false\n2 2 false\n", 0),
    ("tests/run/other_orders", &[], "[\"home\", \"shop\", \"mill\"]\npear\nfig\napple\n[score(points: ordered.down(value: 30), name: \"Ann\"), score(points: ordered.down(value: 20), name: \"Bo\"), score(points: ordered.down(value: 20), name: \"Cy\")] 2 1\n0.5 2\n-0.0 1\n0.0 1\nNaN 2\ntrue true\n", 0),
    ("tests/run/loops_that_take", &[], "[\"a\", \"bc\"]\nok(\"long one\") err(odd(\"!\")) ok(\"none\")\n8\n[\"a\", \"b\", \"c\"] [1, 2, 3, 4]\n499500\n[\"d\", \"e\", \"g!\"]\n", 0),
    ("tests/run/who_needs_whom", &[], "ast: parse lex ast check types emit main lint\ncheck: check emit main lint\nmain: main\nnobody:\nlint begins like another\n7 true false\n", 0),
    ("tests/run/given_on_one_path", &[], "if true: gone\nelse: gone\nelse: gone\nelse false: gone\nif false: gone\n  in the arm: 5\nelse: 7\nelse: gone\nelse true: gone\nmatch w: gone\nw\nafter: gone\nmatch 9: gone\n9\nafter: gone\nmatch 4: gone\n4\nafter: gone\nmatch 1: gone\n1\nafter: gone\nb\nafter: gone\na\nafter: gone\nmatch y: gone\ny\nafter: gone\nerrdefer 0: gone\nfailed 0: gone\nfailed 0: gone\nerrdefer 1: gone\nfailed 1: gone\nfailed 1: gone\nfailed 2: 9\nfailed 2: gone\nwith [12]: gone\nlookup 0: gone\nwith [1]: gone\nlookup 5: gone\n1\niter true: gone\n2\niter true: gone\naccess true: gone\n1\niter false: gone\n2\niter false: gone\naccess false: gone\ndeferred 0: still there\n0 s\ndeferred 1: still there\n1 spare\ndeferred 2: still there\n9 none\nnew 0: still there\nnew 2: 3\nnew 3: still there\n", 0),
    ("tests/tasks/given_on_one_path", &[], "older true: none\nnewer true: none\ngot 1\nover true\nfailed true\nover\na\nnewer false: none\nolder false: none\nover false\nfailed false\nover\nnone\n", 0),
    ("tests/tasks/par_await", &[], "8064\n", 0),
    ("tests/tasks/par_inner", &[], "120\n", 0),
    ("tests/tasks/par_files", &[], "7 of 7 have one\n", 0),
    ("tests/tasks/par_away", &[], "60 of 60\n", 0),
    ("tests/tasks/mutex_threads", &[], "5000 313 0 12000\n", 0),
    ("tests/tasks/par_across", &[], "wakes true true\nleaves 20200 200\nfails item 3 0\nlate 4950\ncalled off 40 0\nboxes 7920\none of 6\none of 6\none of 6\none of 6\none of 6\none of 6\n", 0),
    ("tests/tasks/sorted", &[], "5 true\n399 true\n400 true\n3001 true\n", 0),
    ("examples/ledger/ledger", &[JOURNAL], "work      2100.00\nfood       -19.55\nbooks      -30.10\n          2050.35\n", 0),
    ("examples/ledger/ledger", &[JOURNAL, "food"], "2026-03-02      -12.50  lunch with Sam\n2026-03-04       -7.05\n                -19.55\n", 0),
    ("examples/ledger/ledger", &[HELLO], "", 1),
    ("examples/account", &[], "Sam has 300 cents left\n", 0),
    ("examples/calc", &["2 + 3 * (4 - 1)"], "11\n", 0),
    ("examples/calc", &["--", "-(8 / 2) - -1"], "-3\n", 0),
    ("examples/calc", &["1 / (2 - 2)"], "", 1),
    ("examples/calc", &["2 $ 3"], "", 1),
    ("examples/calc", &["(1"], "", 1),
    ("examples/calc", &["9223372036854775807 + 1"], "", 101),
    ("examples/calc", &[], "", 2),
    ("examples/words", &[HELLO], "the: 2\ncat: 1\nand: 1\ndog: 1\n", 0),
    ("examples/words", &["/does/not/exist"], "", 1),
    ("examples/usage", &[SIZES, "size", "40"], "/ 219\n  src 210\n    check.rs 120\n    flow.rs 60\n", 0),
    ("examples/usage", &[SIZES, "depth", "1"], "/ 219\n  src 210\n  README.md 9\n", 0),
    ("examples/usage", &[HELLO, "depth", "1"], "", 1),
    ("examples/usage", &[SIZES, "breadth", "1"], "", 2),
    ("examples/pages/pages", &[PAGES, "post", PAGE_VALUES], "<!doctype html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n<title>Tea &amp; &lt;biscuits&gt;</title>\n<link rel=\"stylesheet\" href=\"/style.css\">\n</head>\n<body>\n<article id=\"tea\">\n<h1>Tea &amp; &lt;biscuits&gt;</h1>\n<p>Water first.</p>\n<p>Then &#34;tea&#34;.</p>\n<p><a href=\"/tags?name=food\">food</a>, <a href=\"/tags?name=a%26b%3Dc\">a&amp;b=c</a></p>\n</article>\n<div class=\"comment\">\n<b><a rel=\"nofollow\" href=\"https://ann.example/?a=1&amp;b=2\">Ann</a></b> &lt;b&gt;Good&lt;/b&gt;\n<div class=\"comment\">\n<b><a rel=\"nofollow\" href=\"about:invalid\">Bo</a></b> Better: &#39;coffee&#39;\n<div class=\"comment\">\n<b>Somebody</b> No.\n</div>\n</div>\n</div>\n<div class=\"comment\">\n<b>Cy</b> &lt;script&gt;alert(1)&lt;/script&gt;\n</div>\n\n<footer>Written by hand.</footer>\n</body>\n</html>\n\n", 0),
    ("examples/pages/pages", &[PAGES, "search", PAGE_VALUES], "<!doctype html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n<title>&#34;tea&#34; &amp; sugar - Search</title>\n<link rel=\"stylesheet\" href=\"/style.css\">\n</head>\n<body>\n<form action=\"/search\"><input name=\"q\" value=\"&#34;tea&#34; &amp; sugar\" ></form>\n<p><a href=\"/notes/tea%2F1\">Tea</a></p>\n<a href=\"?q=%22tea%22%20%26%20sugar&amp;from=20\">More</a>\n<footer>Written by hand.</footer>\n</body>\n</html>\n\n", 0),
    ("examples/pages/pages", &[PAGES, "visits", PAGE_VALUES], "<!doctype html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n<title>Visits</title>\n<link rel=\"stylesheet\" href=\"/style.css\">\n</head>\n<body>\n<table>\n<tr title=\"1 May\"><td>1 May</td><td><i style=\"width: 80%\"></i>120</td></tr>\n<tr title=\"2 May\"><td>2 May</td><td><i style=\"width: 20.5%\"></i>30</td></tr>\n</table>\n<script>\nconst days =  [{\"day\":\"1 May\",\"visits\":120,\"share\":80},{\"day\":\"2 May\",\"visits\":30,\"share\":20.5}] ;\ndocument.title += \" \" + days.length;\n</script>\n<footer>Written by hand.</footer>\n</body>\n</html>\n\n", 0),
    ("examples/pages/pages", &[PAGES, "gone", PAGE_VALUES], "", 1),
    ("examples/merge", &["/does/not/exist", HELLO], "", 1),
    ("examples/merge", &["/does/not/exist", "/nor/this"], "", 1),
    ("tests/run/isolates", &[], "trapped\nat 1, 1000\nat 2, 500\n5 8\n[3, 3, 3, 0, 0, 3, 3, 3]\n", 0),
    ("tests/run/routes", &[], "ok(\"/all: /all /none\")\nerr(refused)\nno route\nok(\"home\")\n", 0),
    ("tests/run/containers", &[], "a\nb\nd\ne\nf\ng\n", 0),
    ("tests/run/errdefer_again", &[], "once 0\n  errdefer: old\n  failed\nonce 1\n  given away: old\n  failed\nonce 2\n  given away: old\n  errdefer: new\n  failed\nonce 3\n  given away: old\n  end: new\n  failed\nonce 4\n  given away: old\n  end: new\nrounds\n  round 0: old\n  round 1: after 0\n  errdefer: after 1\n  failed\ntwo\n  second: old\n  failed\n", 0),
    ("tests/run/blocks", &["0"], "<\n(\ns\n0\n)\n,\n>\nd\n000a\n", 0),
    ("tests/run/blocks", &["1"], "<\n(\ns\n0\n)\n,\n>\nr\n<\n(\ns\n1\n)\n,\n>\nr\nd\n[\"a\", \"b\"] 2\n", 0),
    ("tests/run/blocks", &["2"], "<\n(\ns\n0\n)\n(\ns\n0\n)\nk0\n,\n(\ns\n0\n)\n(\ns\n0\n)\nk1\n,\n>\nr\n<\n(\ns\n1\n)\n(\ns\n1\n)\nk0\n,\n(\ns\n1\n)\n(\ns\n1\n)\nk1\n,\n>\nr\nd\n[\"a\", \"b\"] 8\n", 0),
    ("tests/run/blocks", &["3"], "<\n(\nf\ns\n0\n)\n,\n>\ne\nd\nbad\n", 0),
    ("tests/run/blocks", &["4"], "<\n(\nf\ns\n0\n)\n,\n>\ne\nd\nbad\n", 0),
    ("tests/run/blocks", &["5"], "<\n(\ns\n0\n)\n,\n>\nd\nouter\n", 0),
    ("tests/run/blocks", &["6"], "<\n(\ns\n0\n)\nn\n(\ns\n0\n)\nn\nk0\n,\n(\ns\n0\n)\nn\n(\ns\n0\n)\nn\nk1\n,\n>\nr\n<\n(\ns\n1\n)\nn\n(\ns\n1\n)\nn\nk0\n,\n(\ns\n1\n)\nn\n(\ns\n1\n)\nn\nk1\n,\n>\nr\nd\n[\"aokokokok\", \"bokokokok\"] 8\n", 0),
    ("examples/jq", &["-c", ".[] | select(.born < 1900)", PEOPLE], "{\"name\":\"Ann\",\"born\":1815.0,\"tags\":[\"maths\",\"café\"]}\n", 0),
    ("examples/jq", &["{oldest: .[0].name, n: length}", PEOPLE], "{\n  \"oldest\": \"Ann\",\n  \"n\": 2\n}\n", 0),
    ("examples/jq", &[".[].name.x", PEOPLE], "", 5),
    ("examples/jq", &[".[", PEOPLE], "", 3),
    ("examples/jq", &[".", "/does/not/exist"], "", 2),
    ("tests/run/bodies", &[], "1 -2 red\n", 0),
    ("tests/run/small_functions", &[], "513 1 72623859790382856 578437695752307201 18 3 4\n[4, 24, 32, 255, 7]\n3 7\n", 0),
    ("tests/run/sorting", &[], "1 0\n2 1\n3 2\n4 3\n5 4\n6 5\n7 6\n8 7\n9 8\n10 9\n11 10\n12 11\n13 12\n14 13\n15 14\n16 15\n17 16\n18 17\n19 18\n20 19\n21 20\n21 19\n21 20\n22 19\n23 22\n23 19\n20 18\n20 0\n22 18\n20 1\n22 17\n20 2\n22 16\n21 2\n22 15\n21 3\n23 15\n21 4\n23 14\n21 5\n23 13\n21 6\n23 12\n21 7\n19 12\n19 7\n19 8\n19 9\n", 0),
    ("tests/run/text_in_place", &[], "e(s)d(s) err(odd(3))\nd(s) ok(1)\ne(s14223)d(s14223) err(odd(1))\nd(s18243425) ok(9)\n  said 00\n  said 10\n  said 21\n  said 00\nodd(1)1\n  said 00\n  said 10\n  said 21\n  said 00\ntp[\"p\", \"second\"]2b02\n2\na73a7!\n3012012\nshort3\n", 0),
    ("tests/run/audit_release", &[], "-1\n", 0),
    ("tests/run/writing", &[], "é one\ntwo.\n", 0),
    ("examples/search", &["hello", "tests/hello.txt", "tests/people.json"], "", 1),
    ("examples/search", &["-i", "MATHS", "tests/people.json", "/does/not/exist"], "tests/people.json:2:  {\"name\": \"Ann\", \"born\": 1815.0, \"tags\": [\"maths\", \"caf\\u00e9\"]},\n", 2),
    ("tests/json/suite", &["tests/json/JSONTestSuite/test_parsing"], READ, 0),
    ("tests/json/suite", &["tests/json/JSONTestSuite/test_transform"], TRANSFORMED, 0),
    ("tests/run/drops", &[], "100010\n", 0),
    ("tests/run/memory", &[], "8191 8191 99999 1\n22602 526199 74034 22180 51015\n", 0),
    ("tests/run/const_edges", &[], "127 -128 4611686018427387904 -1 2147483648 -4\n44 4294967295 18446744073709551613 -1 255\n10 2 2 2 1\n0.33333334 0.3333333432674408 0.30000000000000004 1.8446744073709552e19 255 -9223372036854775808 true 9998\n5 4 3642105 4.25\n", 0),
];

/// What the reader of the library makes of the JSONTestSuite. Only what goes against its names is printed of the first
/// folder, which is nothing, and all of the second.
const READ: &str = "105 taken\n";
const TRANSFORMED: &str = r#"number_-9223372036854775808: ok([-9223372036854775808])
number_-9223372036854775809: ok([-9223372036854775809])
number_1.0: ok([1.0])
number_1.000000000000000005: ok([1.000000000000000005])
number_1000000000000000: ok([1000000000000000])
number_10000000000000000999: ok([10000000000000000999])
number_1e-999: ok([1E-999])
number_1e6: ok([1E6])
number_9223372036854775807: ok([9223372036854775807])
number_9223372036854775808: ok([9223372036854775808])
object_key_nfc_nfd: ok({"é":"NFC","é":"NFD"})
object_key_nfd_nfc: ok({"é":"NFD","é":"NFC"})
object_same_key_different_values: err(line 1, column 8, at a: this name comes twice)
object_same_key_same_value: err(line 1, column 8, at a: this name comes twice)
object_same_key_unclear_values: err(line 1, column 9, at a: this name comes twice)
string_1_escaped_invalid_codepoint: err(line 1, column 3, at [0]: this is half of a pair and stands for no character)
string_1_invalid_codepoint: err(line 1, column 3, at [0]: this is no UTF-8)
string_2_escaped_invalid_codepoints: err(line 1, column 3, at [0]: this is half of a pair and stands for no character)
string_2_invalid_codepoints: err(line 1, column 3, at [0]: this is no UTF-8)
string_3_escaped_invalid_codepoints: err(line 1, column 3, at [0]: this is half of a pair and stands for no character)
string_3_invalid_codepoints: err(line 1, column 3, at [0]: this is no UTF-8)
string_with_escaped_NULL: ok(["A\u0000B"])
0 taken
"#;

/// Programs that call C, which only a compiled one can.
const BUILT: &[(&str, &[&str], &str, i32)] = &[
    ("examples/qsort", &["12.5", "3.25", "12.05"], "3.25 s: runner 2\n12.05 s: runner 3\n12.5 s: runner 1\n", 0),
    ("tests/run/calls_c", &[], "5 65 true false 1024.0 [1, 7, 7, 4]\n", 3),
    ("tests/run/c_pointers", &[], "0 5 2 2\n17\nnot there\n3 8\n0\n", 0),
    ("examples/date", &["1700000000", "%Y-%m-%d %H:%M:%S"], "2023-11-14 22:13:20\n", 0),
    ("examples/date", &["-1", "%A"], "Wednesday\n", 0),
    ("examples/date", &["9223372036854775807", "%A"], "", 1),
    ("examples/date", &["today", "%A"], "", 2),
    ("examples/qsort", &["12.5", "never"], "", 2),
];

/// The argument of `tests/run/c_traps.wave`, and what it stops with.
const C_TRAPS: &[(&str, &str)] = &[
    ("text", "C would take the zero in this text for its end"),
    ("text by pointer", "C would take the zero in this text for its end"),
    ("null", "`strstr` gave back null, and its result is no `option`"),
    ("length", "this `requires` of `memcmp` is false"),
    ("optional text", "C would take the zero in this text for its end"),
    ("optional struct", "`timespec_get` left a `option[timespec]` that breaks this invariant"),
    ("limit", "`string.from_c` with a limit of -1"),
    ("over", "`posix_memalign` would put another pointer over a `cptr[block]` that nobody ended"),
    ("result", "this `ensures` of `labs` is false: the sides are 10 and 10"),
    ("requires", "this `requires` of `memset` is false: the sides are 9 and 8"),
    ("invariant", "`memset` left a `div_t` that breaks this invariant"),
];

/// `--audit` has the `audit` clauses run in what is built, and without it they rest. One build follows the other at one
/// path, so that nothing kept of the first serves the second.
#[test]
fn audit_clauses_run_where_they_are_asked_for() {
    let path = wave("tests/run/audit_release");
    let ways: [(&[&str], bool, &str); 3] = [(&["--pieces"], true, "-1\n"), (&["--pieces", "--audit"], false, "trap: this `requires` of `first` is false"), (&["--pieces"], true, "-1\n")];
    for (extra, ends_well, says) in ways {
        let (ok, text) = output(&mut Command::new(build(&path, "audited", extra).unwrap()));
        assert!(ok == ends_well && text.contains(says), "{extra:?}: {text}");
    }
}

fn wrong_output(command: &mut Command, (program, args, prints, code): &(&str, &[&str], &str, i32)) -> Option<String> {
    let out = command.args(*args).output().unwrap();
    let printed = String::from_utf8_lossy(&out.stdout);
    (printed != *prints || out.status.code() != Some(*code)).then(|| format!("{program} {args:?}: printed {printed:?}, exit {:?}, {}", out.status.code(), String::from_utf8_lossy(&out.stderr)))
}

fn wave(program: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(program).with_extension("wave")
}

/// `.cargo/config.toml` and `tools/cache.py` keep whatever is built here out of the user's own cache.
#[test]
fn nothing_here_fills_the_users_cache() {
    let mut wrong = Vec::new();
    if std::env::var("WAVE_CACHE").ok().is_none_or(|c| !c.starts_with(env!("CARGO_MANIFEST_DIR"))) {
        wrong.push("these tests".to_string());
    }
    let mut folders: Vec<PathBuf> = ["tests", "tools", "experiments"].map(|f| Path::new(env!("CARGO_MANIFEST_DIR")).join(f)).into();
    while let Some(folder) = folders.pop() {
        for path in std::fs::read_dir(folder).unwrap().map(|f| f.unwrap().path()) {
            if path.is_dir() {
                folders.push(path);
            } else if path.extension().is_some_and(|e| e == "py") {
                let text = std::fs::read_to_string(&path).unwrap();
                // Whoever has `WAVE` from another script imports what that one does.
                if (text.contains("\nWAVE = ") || text.contains("\"debug\" / \"wave\"")) && text.contains("\"build\"") && !text.lines().any(|l| l.strip_prefix("import ").is_some_and(|all| all.split(", ").any(|m| m == "cache"))) {
                    wrong.push(path.display().to_string());
                }
            }
        }
    }
    report(wrong);
}

/// Every file that ends in `.wave`, wherever it lies, but for what is built.
fn wave_files(dir: &Path, found: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).unwrap().map(|f| f.unwrap().path()) {
        if entry.is_dir() {
            let name = entry.file_name().unwrap().to_string_lossy();
            if name != "target" && !name.starts_with('.') {
                wave_files(&entry, found);
            }
        } else if entry.extension().is_some_and(|e| e == "wave") {
            found.push(entry);
        }
    }
}

/// `self/`, the compiler in Wave, gives the same tokens, tree, layout and mistakes as this one for every file of the
/// repository, and what its passes promise each other holds on each.
#[test]
fn the_compiler_in_wave_agrees_with_this_one() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = Vec::new();
    wave_files(root, &mut files);
    let mut files: Vec<&Path> = files.iter().map(|p| p.strip_prefix(root).unwrap()).collect();
    files.sort();
    // All that is compared runs on a build that keeps the `audit` clauses and has no sanitizers, which make it ten times slower.
    let program = Path::new(env!("CARGO_TARGET_TMPDIR")).join("self-judged-fast");
    let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(root.join("self/self.wave")).arg("-o").arg(&program).arg("--audit"));
    assert!(ok, "{text}");
    let said = |mut command: Command| {
        let (ok, text) = output(command.args(&files).current_dir(root));
        assert!(ok, "{text}");
        text
    };
    let mut ours = Command::new(env!("CARGO_BIN_EXE_wave"));
    ours.arg("dump");
    let mut theirs = Command::new(&program);
    theirs.arg("dump");
    let (ours, theirs) = (said(ours), said(theirs));
    let by_file = |text: &str| text.split("\n== ").map(|s| s.trim_start_matches("== ").trim_end().to_string()).collect::<Vec<_>>();
    let (ours, theirs) = (by_file(&ours), by_file(&theirs));
    assert_eq!(ours.len(), files.len());
    let differs = ours.iter().zip(&theirs).filter(|(a, b)| a != b).map(|(a, b)| {
        let line = a.lines().zip(b.lines()).position(|(a, b)| a != b).unwrap_or_else(|| a.lines().count().min(b.lines().count()));
        let name = a.lines().next().unwrap_or("");
        format!("{name}, line {line}: {:?} here and {:?} there", a.lines().nth(line), b.lines().nth(line))
    });
    report(differs.collect());
    assert_eq!(theirs.len(), files.len());
    same_names(root, &program, &files);
    same_bodies(root, &program, &files);
    said({
        let mut verify = Command::new(&program);
        verify.arg("verify");
        verify
    });
    watched(root, &files);
}

/// The sanitizers watch `self/` over itself and every fourth of the refused programs, by name. Over all files they take
/// minutes, so what only they would see on the other files goes unnoticed.
fn watched(root: &Path, files: &[&Path]) {
    let program = build(&root.join("self/self.wave"), "judged", &["--audit"]).unwrap();
    let refused = files.iter().filter(|f| f.starts_with("tests/reject")).step_by(4);
    let chosen: Vec<&Path> = std::iter::once(Path::new("self/self.wave")).chain(refused.copied()).collect();
    for word in ["dump", "names", "typed", "verify"] {
        let (ok, text) = output(sanitized(&program).arg(word).args(&chosen).current_dir(root));
        assert!(ok, "{word}: {}", text.chars().rev().take(4000).collect::<String>().chars().rev().collect::<String>());
    }
}

/// Where `self/` collects another thing than this compiler: the folder, what the two say first, in how many files, and why.
/// A row that no file needs any more fails the test.
const NOT_YET: &[(&str, &str, &str, &str)] = &[
    ("packages/brotli/examples/", "part none", "part unread", "self/ reads no dependencies of a package"),
    ("tests/brotli/", "part none", "part unread", "self/ reads no dependencies of a package"),
    ("packages/https/", "part none", "part unread", "self/ reads no dependencies of a package"),
    ("tests/https/", "part none", "part unread", "self/ reads no dependencies of a package"),
    ("tests/websockets/", "part none", "part unread", "self/ reads no dependencies of a package"),
    ("tests/tls/", "part none", "part unread", "self/ reads no dependencies of a package"),
    ("experiments/stays-up/", "part none", "part unread", "self/ reads no dependencies of a package"),
    ("tests/packages/", "part none", "part unread", "self/ reads no dependencies of a package"),
    ("tests/packages/", "part imports", "part unread", "self/ reads no dependencies of a package"),
    ("tests/packages/", "part project", "part unread", "self/ reads no dependencies of a package"),
    ("tests/packages/", "part project", "part none", "self/ does not check `wave.toml`"),
    ("tests/c/modules/geo/", "part project", "part none", "self/ does not check `wave.toml`"),
];

/// Names and types: the tables that `self/` has are those of this compiler, and it collects the same of every program, or
/// refuses the same at the same places. What only this compiler checks, C (`c`) and all behind declarations (`later`), is
/// told apart in its dump.
fn same_names(root: &Path, program: &Path, files: &[&Path]) {
    let tables = output(Command::new(env!("CARGO_BIN_EXE_wave")).args(["dump", "--tables"]));
    assert_eq!(tables.1, std::fs::read_to_string(root.join("self/tables.wave")).unwrap(), "write self/tables.wave with `wave dump --tables`");
    let said = |mut command: Command, files: &[&Path]| {
        let (ok, text) = output(command.args(files).current_dir(root));
        assert!(ok, "{text}");
        let chunks = text.split("\n== ").map(|s| {
            let lines = s.trim_start_matches("== ").trim_end().lines();
            lines.filter(|l| !l.starts_with("c ") && !l.starts_with("later ")).map(str::to_string).collect::<Vec<_>>()
        });
        chunks.collect::<Vec<_>>()
    };
    let of = |word: &str, files: &[&Path]| {
        let mut ours = Command::new(env!("CARGO_BIN_EXE_wave"));
        ours.args(["dump", &format!("--{word}")]);
        let mut theirs = Command::new(program);
        theirs.arg(word);
        let (ours, theirs) = (said(ours, files), said(theirs, files));
        assert_eq!((ours.len(), theirs.len()), (files.len(), files.len()));
        ours.into_iter().zip(theirs)
    };
    let mut counts = vec![0; NOT_YET.len()];
    let mut wrong = Vec::new();
    for (file, (a, b)) in files.iter().zip(of("names", files)).filter(|(_, (a, b))| a != b) {
        let first = |v: &[String]| v.get(1).cloned().unwrap_or_default();
        let path = file.to_string_lossy().replace('\\', "/");
        match NOT_YET.iter().position(|row| path.starts_with(row.0) && first(&a) == row.1 && first(&b) == row.2) {
            Some(row) => counts[row] += 1,
            None => {
                let line = a.iter().zip(&b).position(|(a, b)| a != b).unwrap_or_else(|| a.len().min(b.len()));
                wrong.push(format!("{path}, line {line} of its names: {:?} here and {:?} there", a.get(line), b.get(line)));
            }
        }
    }
    let stale = NOT_YET.iter().zip(&counts).filter(|(_, n)| **n == 0).map(|(row, _)| format!("no file of {} differs as {} to {} any more: take its row away", row.0, row.1, row.2));
    wrong.extend(stale);
    report(wrong);
    let one = [Path::new("self/span.wave")];
    for (a, b) in of("library", &one) {
        assert_eq!(a, b, "std.wave is read in another way");
    }
}

/// What `self/` does not check in a body yet, and where each reason must not come up. A reason without a row fails the test,
/// and so does a row whose reason comes up nowhere: what is built takes its row away and cannot come back.
const UNBUILT: &[(&str, &[&str])] = &[
    ("embed", &["self/"]),
    ("yield", &[]),
    ("c", &["self/"]),
    ("nursery", &["self/"]),
    ("par for", &["self/"]),
    ("isolate", &[]),
    ("channel", &["self/"]),
    ("for in move", &["self/"]),
    ("const number", &["self/"]),
    ("const call", &["self/"]),
    ("const library", &["self/"]),
];

/// Where this compiler refuses something only when it looks at the program as a whole, which `self/` does not do yet: the
/// folder and why it has such files. A row that no longer holds fails the test.
const WHOLE: &[(&str, &str)] = &[
    ("tests/reject/", "programs that a check of the whole program refuses"),
    ("experiments/", "programs kept for the mistake that such a check finds"),
];

/// What `self/` also says of a program as a whole: what is too large, and a constant that cannot be computed.
const SAID_ALSO: &[&str] = &["  error E0104 ", "  error E0126 ", "  error E0615 "];

/// The parts of a dump of typed trees for one file: how far it got, what each definition says, and what is said of the
/// program as a whole.
fn definitions(chunk: &str) -> (&str, std::collections::BTreeMap<&str, Vec<&str>>, Vec<&str>) {
    let mut lines = chunk.lines().skip(1);
    let head = lines.next().unwrap_or("");
    let mut defs = std::collections::BTreeMap::new();
    let (mut now, mut whole, mut said): (Option<&mut Vec<&str>>, bool, Vec<&str>) = (None, false, Vec::new());
    for line in lines {
        if line.starts_with("def ") {
            now = Some(defs.entry(line).or_insert_with(Vec::new));
        } else if line == "whole" {
            (now, whole) = (None, true);
        } else if let Some(of) = &mut now {
            of.push(line);
        } else {
            if whole {
                said.push(line);
            }
        }
    }
    (head, defs, said)
}

/// The bodies: each definition has the same typed tree, or is refused with the same codes at the same places.
fn same_bodies(root: &Path, program: &Path, files: &[&Path]) {
    let said = |mut command: Command| {
        let (ok, text) = output(command.args(files).current_dir(root));
        assert!(ok, "{}", text.chars().take(2000).collect::<String>());
        format!("\n{text}").split("\n== ").skip(1).map(str::to_string).collect::<Vec<_>>()
    };
    let mut ours = Command::new(env!("CARGO_BIN_EXE_wave"));
    ours.args(["dump", "--typed"]);
    let mut theirs = Command::new(program);
    theirs.arg("typed");
    let (ours, theirs) = (said(ours), said(theirs));
    assert_eq!((ours.len(), theirs.len()), (files.len(), files.len()));
    let mut seen = std::collections::HashSet::new();
    let (mut unbuilt, mut whole, mut wrong) = (vec![0; UNBUILT.len()], vec![0; WHOLE.len()], Vec::new());
    let mut checked = 0;
    for (file, (a, b)) in files.iter().zip(ours.iter().zip(&theirs)) {
        let path = file.to_string_lossy().replace('\\', "/");
        let ((a_head, a, mut a_whole), (b_head, mut b, mut b_whole)) = (definitions(a), definitions(b));
        // Ownership is not checked there yet, and here a program that breaks its rules has no constant computed.
        if a_whole.contains(&"  later flow") {
            b.values_mut().for_each(|y| y.retain(|line| !line.starts_with("  value ")));
            b_whole.retain(|line| !line.starts_with("  error E0615 "));
        }
        // Where all of a file is built, sizes and constants are said alike. What else is said of a whole program has a row.
        if b.values().all(|y| !y.first().is_some_and(|line| line.starts_with("  unbuilt "))) {
            let also = a_whole.iter().copied().filter(|line| SAID_ALSO.iter().any(|code| line.starts_with(code))).collect::<Vec<_>>();
            if also != b_whole {
                wrong.push(format!("{path}: of the whole program {also:?} here and {b_whole:?} there"));
            }
            a_whole.retain(|line| !also.contains(line));
        }
        if !a_whole.is_empty() {
            match WHOLE.iter().position(|row| path.starts_with(row.0)) {
                Some(row) => whole[row] += 1,
                None => wrong.push(format!("{path}: refused for the program as a whole, and no row of WHOLE has its folder")),
            }
        }
        if a_head != b_head || b_head == "part unread" {
            // Where the two do not get as far as each other, the names have said so and counted it.
            if !NOT_YET.iter().any(|row| path.starts_with(row.0)) {
                wrong.push(format!("{path}: {a_head:?} here and {b_head:?} there"));
            }
            continue;
        }
        if a.keys().ne(b.keys()) {
            wrong.push(format!("{path}: not the same definitions"));
            continue;
        }
        // Constants are computed when nothing is wrong. Where something is not built, only this compiler may know of it.
        let partial = b.values().any(|y| y.first().is_some_and(|line| line.starts_with("  unbuilt ")));
        for ((head, mut x), mut y) in a.into_iter().zip(b.into_values()) {
            if !seen.insert(head.to_string()) {
                continue;
            }
            // A value that is not computed there is counted by its reason, like a body that is not checked.
            if let Some(why) = y.last().and_then(|line| line.strip_prefix("  value unbuilt ")) {
                match UNBUILT.iter().position(|row| row.0 == why) {
                    Some(row) => unbuilt[row] += 1,
                    None => wrong.push(format!("{path}, {head}: no row says that `{why}` is not built")),
                }
                y.pop();
                x.pop_if(|line| line.starts_with("  value "));
            }
            if partial && !x.iter().any(|line| line.starts_with("  value ")) {
                y.pop_if(|line| line.starts_with("  value "));
            }
            match y.first().and_then(|line| line.strip_prefix("  unbuilt ")) {
                Some(why) => match UNBUILT.iter().position(|row| row.0 == why) {
                    Some(row) if UNBUILT[row].1.iter().any(|folder| head.trim_start_matches("def ").starts_with(folder)) => {
                        wrong.push(format!("{path}, {head}: `{why}` must not come up here"))
                    }
                    Some(row) => unbuilt[row] += 1,
                    None => wrong.push(format!("{path}, {head}: no row says that `{why}` is not built")),
                },
                None if x != y => {
                    let line = x.iter().zip(&y).position(|(x, y)| x != y).unwrap_or_else(|| x.len().min(y.len()));
                    wrong.push(format!("{path}, {head}, line {line}: {:?} here and {:?} there", x.get(line), y.get(line)));
                }
                None => checked += 1,
            }
        }
    }
    let why = UNBUILT.iter().zip(&unbuilt).map(|(row, n)| format!("{} {n}", row.0)).collect::<Vec<_>>();
    eprintln!("bodies: {checked} definitions agree; not built: {}; whole program: {whole:?} files", why.join(", "));
    wrong.extend(UNBUILT.iter().zip(&unbuilt).filter(|(_, n)| **n == 0).map(|(row, _)| format!("nothing is not built for `{}`: take its row away", row.0)));
    wrong.extend(WHOLE.iter().zip(&whole).filter(|(_, n)| **n == 0).map(|(row, _)| format!("no file of {} is refused as a whole: take its row away", row.0)));
    report(wrong);
}

/// Arguments and indexes in any number are refused, and not read until the stack is full.
#[test]
fn any_depth_of_calls_is_refused() {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join("calls_without_end.wave");
    for (open, close) in [("f(", ")"), ("v[", "]")] {
        let levels = 2_000_000;
        std::fs::write(&path, format!("fn f() {{ {}1{} }}\n", open.repeat(levels), close.repeat(levels))).unwrap();
        let (ok, text) = check(&path);
        assert!(!ok && text.contains(": E0002 this is more than 1000 levels deep"), "{}", text.chars().take(200).collect::<String>());
    }
}

/// Compiles with every check Clang has. The program itself fails when it leaves memory behind.
fn build(path: &Path, purpose: &str, extra: &[&str]) -> Result<PathBuf, String> {
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{}-{purpose}", path.file_stem().unwrap().to_str().unwrap()));
    let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(path).arg("-o").arg(&out).arg("--sanitize").args(extra));
    if ok { Ok(out) } else { Err(format!("{}: {text}", path.display())) }
}

/// Does `one` for each item, a few at a time, and collects what went wrong.
fn all_of<T: Sync>(items: &[T], one: impl Fn(&T) -> Option<String> + Sync) {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let work = || std::iter::from_fn(|| items.get(next.fetch_add(1, std::sync::atomic::Ordering::SeqCst))).filter_map(&one).collect::<Vec<_>>();
    report(std::thread::scope(|s| {
        let threads: Vec<_> = (0..8).map(|_| s.spawn(work)).collect();
        threads.into_iter().flat_map(|t| t.join().unwrap()).collect()
    }));
}

/// Those of `RUNS` that need `io.fs`, `io.net` or `io.proc`, which `run` refuses on Windows.
const MORE_THAN_WINDOWS: &[&str] = &[
    "tests/tasks/par_inner", "tests/tasks/par_files", "tests/tasks/par_across", "examples/ledger/ledger", "examples/words", "examples/usage", "examples/pages/pages", "examples/merge", "examples/jq", "examples/search", "tests/json/suite",
];

#[test]
fn programs_print_what_they_should() {
    report(RUNS.iter().filter_map(|run| {
        let refused = cfg!(windows) && MORE_THAN_WINDOWS.contains(&run.0);
        wrong_output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("run").arg(wave(run.0)), &if refused { (run.0, run.1, "", 2) } else { *run })
    }).collect());
}

/// Arguments, and what is said to be missing.
#[cfg(windows)]
const REFUSED: &[(&[&str], &str)] = &[
    (&["build", "examples/calc.wave"], "`wave build`"),
    (&["ci"], "`wave ci`"),
    (&["add", "nowhere"], "`wave add`"),
    (&["run", "examples/words.wave", "tests/hello.txt"], "`wave run` of a program that needs `io.fs.read`"),
    (&["facts", "tests/ask/traps.wave", "traps.own"], "the stack, the frames and the loops of a function"),
];

#[cfg(windows)]
#[test]
fn what_windows_does_not_have_is_refused_by_name() {
    report(REFUSED.iter().filter_map(|(args, what)| {
        let (_, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).args(*args).current_dir(env!("CARGO_MANIFEST_DIR")));
        let said = format!("E0001 not in 0.3: {what} on Windows");
        (!text.contains(&said)).then(|| format!("{args:?}: {text}"))
    }).collect());
}

#[test]
fn compiled_programs_print_the_same() {
    prints_the_same("whole", &[]);
}

/// Every function by itself, as only a long program has them. The runtime has its variables once all the same.
#[test]
fn programs_in_pieces_print_the_same() {
    prints_the_same("pieces", &["--pieces"]);
}

/// The runtime has these inside a function, and no harm comes from one in each piece: how many threads there may be, room that
/// is written before it is read, and what only the start of a program uses.
const EACH_ITS_OWN: &[&str] = &["most", "piece", "room", "here", "there"];

/// A piece that had a variable of the runtime for itself would not see what the others do.
#[test]
fn pieces_share_what_can_change() {
    let cache = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("shared-{}", std::process::id()));
    std::fs::create_dir_all(&cache).unwrap();
    for program in ["tests/tasks/par_across", "tests/tasks/par_away", "tests/tasks/deadlocks", "tests/run/memory", "tests/run/isolates", "examples/server", "tests/net/children", "tests/c/hook/hook", "tests/c/hook/wrong"] {
        let out = cache.join("out");
        let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).env("WAVE_CACHE", &cache).arg("build").arg(wave(program)).arg("--pieces").arg("-o").arg(out));
        assert!(ok, "{program}: {text}");
    }
    for object in results(&cache) {
        let (_, text) = output(Command::new("nm").arg(object.join("object")));
        // Only the piece with `main` tells of a crash, so what `crash.h` remembers is there alone.
        if text.lines().any(|l| [" T main", " T _main", " T wave_x86_64_v3"].iter().any(|main| l.ends_with(main))) {
            continue;
        }
        for l in text.lines() {
            let [.., kind, name] = l.split(' ').collect::<Vec<_>>()[..] else { continue };
            let name = name.trim_start_matches('_');
            // What the program has as data never changes.
            let own = name.contains('$') || name.rsplit('.').next().is_some_and(|n| EACH_ITS_OWN.contains(&n));
            assert!(!["b", "d"].contains(&kind) || !name.starts_with("wave_") || own, "a piece has a `{name}` of its own");
        }
    }
    std::fs::remove_dir_all(&cache).unwrap();
}

/// The smallest functions of the library, and one with contracts, cost what is written in them, wherever they are called: each
/// piece has a copy, and Clang builds it in.
#[test]
fn small_functions_are_built_in() {
    let cache = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("small-{}", std::process::id()));
    std::fs::create_dir_all(&cache).unwrap();
    let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).env("WAVE_CACHE", &cache).arg("build").arg(wave("tests/run/small_functions")).arg("--pieces").arg("-o").arg(cache.join("out")));
    assert!(ok, "{text}");
    let (mut own, mut called) = (0, vec![]);
    for object in results(&cache) {
        let (_, text) = output(Command::new("nm").arg(object.join("object")));
        for name in ["u16_at", "u32_at", "u64_at", "ones", "trailing_zeros", "reverse_bytes", "capped"] {
            own += text.lines().filter(|l| l.contains(&format!("{name}$")) && !l.contains(" U ")).count();
            called.extend(text.lines().filter(|l| l.contains(&format!("{name}$")) && l.contains(" U ")).map(str::to_string));
        }
    }
    std::fs::remove_dir_all(&cache).unwrap();
    assert!(own >= 7 && called.is_empty(), "{own} are there, and these are called: {called:?}");
}

/// The library is itself a program: what `check` tries of it holds when compiled too.
#[test]
fn the_library_holds_when_compiled() {
    all_of(&programs("src/std"), |p| match build(p, "std", &["--pieces", "--tests"]).map(|program| output(&mut Command::new(program))) {
        Ok((true, _)) => None,
        Ok((_, said)) | Err(said) => Some(format!("{}: {said}", p.display())),
    });
}

fn prints_the_same(how: &str, extra: &[&str]) {
    let runs: Vec<_> = RUNS.iter().chain(BUILT).enumerate().collect();
    all_of(&runs, |(i, run)| match build(&wave(run.0), &format!("{how}{i}"), extra) {
        Ok(program) => wrong_output(&mut Command::new(program), run),
        Err(text) => Some(text),
    });
}

/// What `wave cache` says is there.
fn kept(cache: &Path) -> usize {
    let (_, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).env("WAVE_CACHE", cache).arg("cache"));
    text.lines().last().and_then(|l| l.split(' ').next()).unwrap().parse().unwrap()
}

/// What is done to a program or to the cache between two builds, and how many of its pieces are compiled again.
type Step = (&'static str, fn(&Path, &Path), usize);
const STEPS: &[Step] = &[
    ("nothing", |_, _| {}, 0),
    // The first piece has the places of all traps, and the others do not say where they are.
    ("a line above everything", |program, _| edited(program, "fn ", "// new\nfn "), 1),
    ("a body", |program, _| edited(program, "r.steps > most_steps", "most_steps < r.steps"), 1),
    ("a short body, which another piece has as well", |program, _| edited(program, "c >= '0' and", "c > '/' and"), 2),
    ("and back", |program, _| edited(program, "c > '/' and", "c >= '0' and"), 0),
    // The calls behind it stay as they are. Its place is in the first piece.
    ("a call of C in a body, before another", |program, _| edited(program, "    let file = flags", "    _ = toupper(98)\n    let file = flags"), 2),
    // Each of these is found out by its checksum, and made again in its place.
    ("damage", |_, cache| results(cache).iter().for_each(|r| std::fs::write(r.join("object"), "no object").unwrap()), 0),
    ("half a result", |_, cache| results(cache).iter().for_each(|r| std::fs::remove_file(r.join("sum")).unwrap()), 0),
];

fn edited(program: &Path, from: &str, to: &str) {
    let text = std::fs::read_to_string(program).unwrap();
    assert!(text.contains(from), "{from}");
    std::fs::write(program, text.replacen(from, to, 1)).unwrap();
}

fn results(cache: &Path) -> Vec<PathBuf> {
    std::fs::read_dir(cache.join("results")).unwrap().map(|e| e.unwrap().path()).filter(|p| p.is_dir()).collect()
}

/// A build finds what did not change, and gives the same bytes whatever it finds.
#[test]
fn object_files_are_kept() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("kept-{}", std::process::id()));
    let (cache, none, program) = (dir.join("cache"), dir.join("none"), dir.join("jq.wave"));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::copy(wave("examples/jq"), &program).unwrap();
    edited(&program, "pub fn main(args: vec[string]) -> u8 needs { ", "extern \"c\" fn toupper(c: c_int) -> c_int needs { ffi }\n\npub fn main(args: vec[string]) -> u8 needs { ffi, ");
    edited(&program, "    let q = parse_query", "    _ = toupper(97)\n    let q = parse_query");
    let built = |cache: &Path| {
        let out = dir.join("jq");
        let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).env("WAVE_CACHE", cache).arg("build").arg(&program).arg("-o").arg(&out));
        assert!(ok, "{text}");
        std::fs::read(out).unwrap()
    };
    built(&cache);
    let mut all = kept(&cache);
    assert!(all > 2, "{all} pieces");
    for (what, change, new) in STEPS {
        change(&program, &cache);
        let bytes = built(&cache);
        assert_eq!(kept(&cache), all + new, "after {what}");
        all += new;
        assert!(output(Command::new(env!("CARGO_BIN_EXE_wave")).env("WAVE_CACHE", &none).args(["cache", "clean"])).0);
        assert!(bytes == built(&none), "after {what} the program is another one than without the cache");
    }
    // What stands around Clang counts too, and so do its options.
    let system = dir.join("system");
    std::fs::create_dir_all(&system).unwrap();
    let around = |name: &str, value: &std::ffi::OsStr, how: &[&str]| {
        output(Command::new(env!("CARGO_BIN_EXE_wave")).env("WAVE_CACHE", &cache).env(name, value).arg("build").arg(&program).args(how).arg("-o").arg(dir.join("around"))).0
    };
    let pieces = all - STEPS.iter().map(|s| s.2).sum::<usize>();
    for (name, value, how) in [("CCC_OVERRIDE_OPTIONS", "#+-fno-vectorize".as_ref(), &[][..]), ("C_INCLUDE_PATH", system.as_os_str(), &[]), ("NOTHING", "".as_ref(), &["--sanitize"])] {
        for new in [pieces, 0] {
            assert!(around(name, value, how));
            assert_eq!(kept(&cache), all + new, "with {name} {value:?} {how:?}");
            all += new;
        }
    }
    for (text, fine) in [("#include_next <stdio.h>\n", true), ("#error changed\n", false)] {
        std::fs::write(system.join("stdio.h"), text).unwrap();
        assert!(around("C_INCLUDE_PATH", system.as_os_str(), &[]) == fine, "a header of the system became {text}");
    }
    std::fs::remove_file(system.join("stdio.h")).unwrap();
    assert!(around("C_INCLUDE_PATH", system.as_os_str(), &[]));
    std::fs::write(system.join("stdio.h"), "#error new\n").unwrap();
    assert!(!around("C_INCLUDE_PATH", system.as_os_str(), &[]), "a new header hides one of the system");
    // The object of a library hides what is not to be seen, also when it is an old one.
    let library = || {
        let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).env("WAVE_CACHE", &cache).arg("build").arg("--lib").arg(wave("tests/lib/kit")).arg("-o").arg(dir.join("kit")));
        assert!(ok, "{text}");
        std::fs::read(dir.join("libkit.a")).unwrap()
    };
    all = kept(&cache);
    let new = library();
    assert_eq!(kept(&cache), all + 1);
    // Neither has the second in it when it was made.
    std::thread::sleep(std::time::Duration::from_millis(1100));
    assert!(library() == new && kept(&cache) == all + 1);
    // Two at once make the same results, and none of them is in the way of the other.
    assert!(output(Command::new(env!("CARGO_BIN_EXE_wave")).env("WAVE_CACHE", &cache).args(["cache", "clean"])).0);
    assert_eq!(kept(&cache), 0);
    let two = |name: &str| {
        // The name of a program is part of it on macOS, and its folder is not.
        let out = dir.join(name).join("jq2");
        std::fs::create_dir_all(dir.join(name)).unwrap();
        let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).env("WAVE_CACHE", &cache).arg("build").arg(&program).arg("-o").arg(&out));
        assert!(ok, "{text}");
        std::fs::read(out).unwrap()
    };
    let (a, b) = std::thread::scope(|s| {
        let other = s.spawn(|| two("a"));
        (two("b"), other.join().unwrap())
    });
    assert!(a == b);
    assert!(results(&cache).iter().all(|r| !r.file_name().unwrap().to_str().unwrap().starts_with('.')));
    // Whoever cleans up may take the whole folder away.
    std::fs::remove_dir_all(&cache).unwrap();
    assert_eq!(kept(&cache), 0);
    assert!(built(&cache) == built(&none) && kept(&cache) == pieces);
    std::fs::remove_dir_all(&dir).unwrap();
}

/// Linux alone has a file that is always full.
#[cfg(target_os = "linux")]
#[test]
fn what_was_printed_does_not_get_lost_in_silence() {
    // One that says nothing about its end, and one that has a code of its own.
    for (name, args, wanted) in [("tests/run/bodies", &[][..], 1), ("examples/jq", &[".[].name.x", PEOPLE][..], 5), ("examples/jq", &[".", PEOPLE][..], 1)] {
        let built = build(&wave(name), &format!("full-{wanted}"), &[]).unwrap();
        let mut run = Command::new(env!("CARGO_BIN_EXE_wave"));
        run.arg("run").arg(wave(name));
        for command in [&mut run, &mut Command::new(built)] {
            let full = std::fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
            let out = command.args(args).current_dir(env!("CARGO_MANIFEST_DIR")).stdout(full).output().unwrap();
            let said = String::from_utf8_lossy(&out.stderr);
            assert_eq!(out.status.code(), Some(wanted), "{name}: {said}");
            assert_eq!(said.contains("not all that was printed has arrived: No space left on device"), wanted == 1, "{name}: {said}");
        }
    }
}

#[test]
fn nobody_has_to_read_what_is_printed() {
    let built = build(&wave("tests/run/bodies"), "unread", &[]).unwrap();
    let mut run = Command::new(env!("CARGO_BIN_EXE_wave"));
    run.arg("run").arg(wave("tests/run/bodies"));
    for command in [&mut run, &mut Command::new(built)] {
        let (reads, writes) = std::io::pipe().unwrap();
        drop(reads);
        let out = command.stdout(writes).output().unwrap();
        assert_eq!((out.status.code(), String::from_utf8_lossy(&out.stderr)), (Some(0), "".into()));
    }
}

#[test]
fn a_program_hears_that_nobody_reads_it() {
    let built = build(&wave("tests/run/writing"), "closed", &[]).unwrap();
    let mut run = Command::new(env!("CARGO_BIN_EXE_wave"));
    run.arg("run").arg(wave("tests/run/writing"));
    for command in [&mut run, &mut Command::new(built)] {
        let mut child = command.arg("on").stdout(std::process::Stdio::piped()).spawn().unwrap();
        drop(child.stdout.take());
        assert_eq!(child.wait().unwrap().code(), Some(3));
    }
}

/// The programs that people get have another allocator than those made to be checked, and Clang has a freer hand.
#[test]
fn programs_as_shipped_print_the_same() {
    let runs: Vec<_> = RUNS.iter().chain(BUILT).collect();
    let names: Vec<&str> = runs.iter().map(|run| run.0).collect::<std::collections::BTreeSet<_>>().into_iter().collect();
    all_of(&names, |name| {
        let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{}-shipped", name.replace('/', "-")));
        let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(wave(name)).arg("-o").arg(&out));
        let wrong: Vec<String> = runs.iter().filter(|run| ok && run.0 == *name).filter_map(|run| wrong_output(&mut Command::new(&out), run)).collect();
        if ok { Some(wrong.join("\n")).filter(|w| !w.is_empty()) } else { Some(text) }
    });
}

/// What `tests/run/module_traps` says on the way out when it is given a word, each `@` followed by a place in `geo/steps.wave`.
const PLACES: &[(&str, &str)] = &[
    ("over", "@:7:5: 200\n@:4:24: trap: 200 + 100 does not fit in `u8`\n"),
    ("down", "@:17:4: trap: the stack is full: 10000 calls deep, in `deeper`; `calls` in wave.toml sets how many\n"),
    ("contract", "@:12:14: trap: this `requires` of `half` is false: the sides are 3 and 3\n"),
    ("here", "#:9:29: trap: 4 + 9223372036854775807 does not fit in `i64`\n"),
    // A zero byte would end the text that C prints.
    ("zero", "#:11:25: trap: this assertion is false: the sides are zero and a\\0b\n"),
    ("lines", "#:12:47: trap: this assertion is false: the sides are lines\\n and lines\\\\n\n"),
    ("stuck", "@:23:11: trap: deadlock: no task can go on, and nothing is left that could wake one\n  the main task, waits in a nursery for its tasks at @:23:11\n  task 1, spawned at @:24:18, waits in `recv` at @:24:35; senders are held by the main task\n"),
];

#[test]
fn a_trap_names_its_file() {
    let path = wave("tests/run/module_traps/module_traps");
    let steps = path.with_file_name("geo/steps.wave").display().to_string();
    let program = build(&path, "places", &[]).unwrap();
    all_of(PLACES, |(word, wanted)| {
        let wanted = wanted.replace('@', &steps).replace('#', &path.display().to_string());
        [Command::new(env!("CARGO_BIN_EXE_wave")).arg("run").arg(&path), &mut Command::new(&program)].into_iter().find_map(|run| {
            let (_, said) = output(run.arg(word));
            // The interpreter also says through which calls it came.
            let said: String = said.lines().filter(|l| !l.starts_with("    in `")).map(|l| format!("{l}\n")).collect();
            (said != wanted).then(|| format!("{word}: {said}"))
        })
    });
}

/// Program, a path inside the folder that `real_directories_are_read_alike` makes, more arguments, what it prints, and its exit code.
#[cfg(unix)]
const LISTED: &[(&str, &str, &[&str], &str, i32)] = &[
    ("tests/run/directories", "", &[], "B.txt regular\nempty directory\ninner directory\n  a.txt regular\n  up symlink\nlinked symlink\nlost symlink\npipe special\nraw regular\nshut directory\n  ! denied\nsocket special\nz é.txt regular\n", 0),
    ("tests/run/directories", "/empty/", &[], "", 0),
    ("tests/run/directories", "/inner/up/inner", &[], "a.txt regular\nup symlink\n", 0),
    ("tests/run/directories", "/none", &[], "! not_found\n", 0),
    ("tests/run/directories", "/lost", &[], "! not_found\n", 0),
    ("tests/run/directories", "/B.txt", &[], "! not_a_directory\n", 0),
    ("tests/run/directories", "/shut", &[], "! denied\n", 0),
    ("tests/run/file_sizes", "/raw", &[], "40\n", 0),
    ("tests/run/file_sizes", "/linked", &[], "20\n", 0),
    ("tests/run/file_sizes", "/none", &[], "not_found\n", 0),
    ("tests/run/file_sizes", "/lost", &[], "not_found\n", 0),
    ("tests/run/file_sizes", "/shut/any", &[], "denied\n", 0),
    ("tests/run/file_sizes", "/B.txt/", &[], "not_a_directory\n", 0),
    ("tests/run/file_sizes", "/B.txt/any", &[], "not_a_directory\n", 0),
    ("tests/run/file_sizes", "/inner", &[], "is_a_directory\n", 0),
    ("tests/run/file_sizes", "/inner/up", &[], "is_a_directory\n", 0),
    ("tests/run/file_sizes", "/socket", &[], "io_failed(22)\n", 0),
    ("tests/run/open_under", "", &["B.txt"], "bbbbbbbbbbbbbbbbbbbb\n", 0),
    ("tests/run/open_under", "", &["inner/a.txt"], "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\n", 0),
    ("tests/run/open_under", "/inner/up/inner/", &["a.txt"], "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\n", 0),
    ("tests/run/open_under", "", &["raw"], "not_text\n", 0),
    // Names that could lead out, though each names a file that is there.
    ("tests/run/open_under", "/inner", &["../B.txt"], "denied\n", 0),
    ("tests/run/open_under", "", &["inner/../B.txt"], "denied\n", 0),
    ("tests/run/open_under", "", &["./B.txt"], "denied\n", 0),
    ("tests/run/open_under", "", &["inner//a.txt"], "denied\n", 0),
    ("tests/run/open_under", "", &["/B.txt"], "denied\n", 0),
    ("tests/run/open_under", "", &["/etc/passwd"], "denied\n", 0),
    ("tests/run/open_under", "", &[""], "denied\n", 0),
    // Links: as the last part, on the way, and one that leads nowhere.
    ("tests/run/open_under", "", &["linked"], "denied\n", 0),
    ("tests/run/open_under", "", &["inner/up/B.txt"], "denied\n", 0),
    ("tests/run/open_under", "", &["inner/up"], "denied\n", 0),
    ("tests/run/open_under", "", &["lost"], "denied\n", 0),
    ("tests/run/open_under", "", &["lost/any"], "denied\n", 0),
    // Neither waits, and neither is opened as a file.
    ("tests/run/open_under", "", &["pipe"], "denied\n", 0),
    ("tests/run/open_under", "", &["socket"], "denied\n", 0),
    ("tests/run/open_under", "/../../../../../../../../../../dev", &["null"], "denied\n", 0),
    ("tests/run/open_under", "", &["inner"], "denied\n", 0),
    ("tests/run/open_under", "", &["shut/any"], "denied\n", 0),
    ("tests/run/open_under", "", &["pipe/any"], "not_a_directory\n", 0),
    ("tests/run/open_under", "", &["B.txt/any"], "not_a_directory\n", 0),
    ("tests/run/open_under", "", &["none"], "not_found\n", 0),
    ("tests/run/open_under", "", &["none/any"], "not_found\n", 0),
    ("tests/run/open_under", "/none", &["any"], "not_found\n", 0),
    ("tests/run/open_under", "/B.txt", &["any"], "not_a_directory\n", 0),
    ("tests/run/open_under", "/pipe", &["any"], "not_a_directory\n", 0),
    // `shut` cannot be opened, which the exit code tells.
    ("examples/largest", "", &["2"], "40 ROOT/raw\n30 ROOT/inner/a.txt\n", 1),
    ("examples/largest", "/inner", &["9"], "30 ROOT/inner/a.txt\n", 0),
    // The last, since it writes a file into the folder.
    ("tests/run/reading", "", &[], "65536 65536 65536 3392 \n65535 65535 65535 3395 \n65537 65537 65537 3389 \n150000 50000 \n199999 1 \n200000 \n200000 \n1 and not_text\n65536 and not_text\n200000 and 0 and 0\nis_a_directory\n", 0),
];

#[cfg(unix)]
#[test]
fn real_directories_are_read_alike() {
    use std::os::unix::fs::{PermissionsExt, symlink};
    let built = ["tests/run/directories", "tests/run/file_sizes", "tests/run/open_under", "tests/run/reading", "examples/largest"].map(|program| (program, build(&wave(program), "listed", &[]).unwrap()));
    // A socket's path must be short, so this is not in the folder for the built programs.
    let root = std::env::temp_dir().join(format!("wave-{}", std::process::id()));
    let shut = |mode| std::fs::set_permissions(root.join("shut"), std::fs::Permissions::from_mode(mode)).unwrap();
    for dir in ["empty", "inner", "shut"] {
        std::fs::create_dir_all(root.join(dir)).unwrap();
    }
    for (name, bytes) in [("z é.txt", &[b'z'; 20][..]), ("B.txt", &[b'b'; 20]), ("inner/a.txt", &[b'a'; 30]), ("raw", &[0xff; 40])] {
        std::fs::write(root.join(name), bytes).unwrap();
    }
    symlink("..", root.join("inner/up")).unwrap();
    symlink("gone", root.join("lost")).unwrap();
    symlink("B.txt", root.join("linked")).unwrap();
    assert!(Command::new("mkfifo").arg(root.join("pipe")).status().unwrap().success());
    let socket = std::os::unix::net::UnixListener::bind(root.join("socket")).unwrap();
    shut(0o000);
    let wrong: Vec<String> = LISTED.iter().flat_map(|(program, inside, more, prints, code)| {
        let at = root.display().to_string();
        let (path, prints) = (format!("{at}{inside}"), prints.replace("ROOT", &at));
        let args: Vec<&str> = [path.as_str()].into_iter().chain(more.iter().copied()).collect();
        let run = (*program, &args[..], prints.as_str(), *code);
        let compiled = &built.iter().find(|b| b.0 == *program).unwrap().1;
        [wrong_output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("run").arg(wave(program)), &run), wrong_output(&mut Command::new(compiled), &run)]
    }).flatten().collect();
    shut(0o755);
    drop(socket);
    std::fs::remove_dir_all(&root).unwrap();
    report(wrong);
}

/// A file that takes the place of another one lets in nobody who was kept out, and a link still leads where it led.
#[cfg(unix)]
#[test]
fn a_file_is_replaced_as_it_was() {
    use std::os::unix::fs::{PermissionsExt, symlink};
    let built = build(&wave("tests/run/replaced"), "replaced", &[]).unwrap();
    all_of(&["run", "built"], |way| {
        let root = std::env::temp_dir().join(format!("wave-replaced-{}-{way}", std::process::id()));
        let mode = |name: &str| std::fs::metadata(root.join(name)).unwrap().permissions().mode() & 0o7777;
        std::fs::create_dir_all(root.join("inner")).unwrap();
        std::fs::write(root.join("any"), "").unwrap();
        for (name, mode) in [("secret", 0o600), ("inner/read", 0o440), ("all", 0o666), ("suid", 0o4755)] {
            std::fs::write(root.join(name), "old").unwrap();
            std::fs::set_permissions(root.join(name), PermissionsExt::from_mode(mode)).unwrap();
        }
        for (name, to) in [("linked", "twice"), ("twice", "inner/read"), ("ahead", "inner/made"), ("round", "round"), ("folder", "inner")] {
            symlink(to, root.join(name)).unwrap();
        }
        let mut command = Command::new(if *way == "run" { env!("CARGO_BIN_EXE_wave").as_ref() } else { built.as_os_str() });
        if *way == "run" {
            command.arg("run").arg(wave("tests/run/replaced"));
        }
        let names = ["secret", "all", "suid", "linked", "ahead", "new", "round", "folder"];
        let (_, said) = output(command.args(names.map(|name| root.join(name))));
        let loops = if cfg!(target_os = "macos") { 62 } else { 40 };
        let modes = ["secret", "all", "suid", "inner/read", "inner/made", "new"].map(mode);
        let wanted = [0o600, 0o666, 0o755, 0o440, mode("any"), mode("any")];
        let read = |name: &str| std::fs::read_to_string(root.join(name)).unwrap();
        let ok = modes == wanted && said == format!("io_failed({loops})\nis_a_directory\n") && read("inner/read") == "new" && read("inner/made") == "new"
            && root.join("twice").is_symlink() && root.join("linked").is_symlink()
            && std::fs::read_dir(&root).unwrap().all(|e| !e.unwrap().file_name().to_string_lossy().starts_with(".wave-"));
        std::fs::remove_dir_all(&root).unwrap();
        (!ok).then(|| format!("{way}: {modes:?} {said}"))
    });
}

/// `examples/search.wave` in a folder with much that a search may stumble over, and few files that it may have open.
#[cfg(unix)]
#[test]
fn a_search_leaves_nothing_out_silently() {
    use std::os::unix::fs::{PermissionsExt, symlink};
    let built = build(&wave("examples/search"), "hard", &[]).unwrap();
    let root = std::env::temp_dir().join(format!("wave-search-{}", std::process::id()));
    let at = |name: &str| root.join(name);
    for dir in ["inner", "many", "shut", ".dot"] {
        std::fs::create_dir_all(at(dir)).unwrap();
    }
    // Longer than what `open` reads ahead, so that each stays open for a while.
    let filler = "nothing here\n".repeat(6000);
    let many: Vec<String> = (100..200).map(|i| format!("many/{i}")).collect();
    many.iter().for_each(|name| std::fs::write(at(name), format!("{filler}needle")).unwrap());
    let long = format!("{}needle", "a".repeat(700_000));
    for (name, bytes) in [("a", &b"one needle\nneedle"[..]), ("binary", b"needle\0"), ("empty", b""), ("raw", b"\xffneedle\xfe\n"), ("long", long.as_bytes()), (".dot/x", b"needle"), ("unread", b"needle")] {
        std::fs::write(at(name), bytes).unwrap();
    }
    symlink("..", at("inner/up")).unwrap();
    symlink("a", at("linked")).unwrap();
    assert!(Command::new("mkfifo").arg(at("pipe")).status().unwrap().success());
    let mode = |name: &str, mode| std::fs::set_permissions(at(name), std::fs::Permissions::from_mode(mode)).unwrap();
    mode("shut", 0o000);
    mode("unread", 0o000);
    let shown = |names: &[&str], n: &dyn Fn(&str) -> &'static str| names.iter().map(|name| format!("{}{}\n", at(name).display(), n(name))).collect::<String>();
    let names: Vec<&str> = [vec!["a", "long"], many.iter().map(String::as_str).collect(), vec!["raw"]].concat();
    let (ways, wave) = ([("run", 0), ("built", 32), ("built", 20), ("built", 0)], wave("examples/search"));
    let wrong = ways.iter().flat_map(|(way, files)| {
        let asked = |args: &[&str]| {
            let limit = if *files > 0 { format!("ulimit -n {files} && ") } else { String::new() };
            let program: &[&std::ffi::OsStr] = if *way == "run" { &[env!("CARGO_BIN_EXE_wave").as_ref(), "run".as_ref(), wave.as_ref()] } else { &[built.as_ref()] };
            let out = Command::new("sh").arg("-c").arg(format!("{limit}exec \"$0\" \"$@\"")).args(program).args(args).arg(&root).output().unwrap();
            (String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned(), out.status.code())
        };
        let refused = format!("search: {}: denied\nsearch: {}: denied\n", at("shut").display(), at("unread").display());
        let counts = shown(&names, &|name| if name == "a" { ":2" } else { ":1" });
        let hidden = shown(&[&[".dot/x"], &names[..]].concat(), &|_| "");
        [("-c", asked(&["-c", "needle"]), counts), ("-.l", asked(&["-.l", "needle"]), hidden)].into_iter()
            .filter(|(_, got, wanted)| *got != (wanted.clone(), refused.clone(), Some(2)))
            .map(|(args, got, _)| format!("{way}, {files} files, {args}: {got:?}")).collect::<Vec<_>>()
    }).collect();
    mode("shut", 0o755);
    std::fs::remove_dir_all(&root).unwrap();
    report(wrong);
}

/// On Linux alone: the file systems of macOS refuse a name that is no UTF-8, so there no such file can be made.
#[cfg(target_os = "linux")]
#[test]
fn files_are_found_whose_names_are_no_text() {
    use std::os::unix::ffi::OsStrExt;
    let root = std::env::temp_dir().join(format!("wave-names-{}", std::process::id()));
    let raw = |name: &[u8]| root.join(std::ffi::OsStr::from_bytes(name));
    std::fs::create_dir_all(raw(b"caf\xe9")).unwrap();
    for name in [&b"caf\xe9/\xff"[..], b"\xc3", "é".as_bytes()] {
        std::fs::write(raw(name), "needle").unwrap();
    }
    let here = root.as_os_str().as_bytes();
    // In the order of the names as a program sees them, where a byte that is no text begins with a zero byte.
    let found = [&b"\xc3"[..], b"caf\xe9/\xff", "é".as_bytes()].map(|name| [here, b"/", name, b":1:needle\n"].concat()).concat();
    let listed = b"\xc3 6 needle needle true\ncaf\xe9 -1 is_a_directory denied true\n\xc3\xa9 6 needle needle true\n".to_vec();
    let mut wrong = vec![];
    for (name, args, wanted) in [("examples/search", vec!["needle"], found), ("tests/run/names", vec![], listed)] {
        let built = build(&wave(name), "raw-names", &[]).unwrap();
        let mut run = Command::new(env!("CARGO_BIN_EXE_wave"));
        run.arg("run").arg(wave(name));
        for command in [&mut run, &mut Command::new(built)] {
            let out = command.args(&args).arg(&root).output().unwrap();
            if out.stdout != wanted {
                wrong.push(format!("{command:?}: {:?} {:?}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)));
            }
            // What `names` writes, so that the next way finds the same.
            for new in [&b"caf\xe9.new"[..], b"\xc3.new", b"\xc3\xa9.new"] {
                let _ = std::fs::remove_file(raw(new));
            }
        }
    }
    std::fs::remove_dir_all(&root).unwrap();
    report(wrong);
}

/// `check` has run them already, so a failure here is the compiler's.
#[test]
fn examples_and_tests_hold_when_compiled() {
    let all: Vec<PathBuf> = ["tests/run", "tests/tasks", "examples"].into_iter().flat_map(programs).filter(|p| !is_later(p) && !has_library(p)).collect();
    let threads = programs("tests/tasks").into_iter().filter(|p| !is_later(p)).map(|p| (p, LOWERINGS[1]));
    let all: Vec<_> = all.into_iter().map(|p| (p, LOWERINGS[0])).chain(threads).collect();
    all_of(&all, |(p, (purpose, how))| match build(p, &format!("tests-{purpose}"), &[&["--tests"], *how].concat()) {
        Ok(program) => Some(output(&mut sanitized(&program))).filter(|(ok, _)| !ok).map(|(_, text)| format!("{purpose}: {text}")),
        Err(text) => Some(text),
    });
}

/// Whoever ends a program of tests ends the test that runs, even with a signal that nobody hears.
#[test]
fn a_test_ends_with_its_program() {
    let c = Path::new(env!("CARGO_TARGET_TMPDIR")).join("orphan.c");
    let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(wave("tests/run/arms")).arg("--tests").arg("-o").arg(&c));
    assert!(ok, "{text}");
    // `check` stops a test without an end before it is compiled, so this one is put in behind it.
    const RUNS: &str = "bool held = cases[i].run(";
    let source = std::fs::read_to_string(&c).unwrap();
    assert!(source.contains(RUNS));
    std::fs::write(&c, source.replace(RUNS, &format!("sleep(30);\n      puts(\"went on\");\n      fflush(stdout);\n      {RUNS}"))).unwrap();
    let program = c.with_extension("");
    let (ok, text) = output(Command::new("clang").args(["-std=gnu11", "-w"]).arg(&c).arg("-lm").arg("-o").arg(&program));
    assert!(ok, "{text}");
    let mut parent = Command::new(program).stdout(Stdio::piped()).spawn().unwrap();
    let runs = || Command::new("pgrep").arg("-P").arg(parent.id().to_string()).output().unwrap().status.success();
    while !runs() {
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
    parent.kill().unwrap();
    // Both hold it open, so it ends with the last of them, and a test that was left behind says so first.
    let mut said = String::new();
    parent.stdout.take().unwrap().read_to_string(&mut said).unwrap();
    parent.wait().unwrap();
    assert!(!said.contains("went on"), "the test went on: {said}");
}

/// A copy of a program with a function that waits.
fn with_a_task(program: &Path, purpose: &str) -> PathBuf {
    let source = std::fs::read_to_string(program).unwrap();
    let import = if source.lines().any(|l| l == "import clock") { "" } else { "import clock\n" };
    let path = copy(program, purpose);
    std::fs::write(&path, format!("{import}{source}\nfn waits_a_while() needs {{ suspend, io.clock }} {{ await clock.sleep(ms(1)) }}\n")).unwrap();
    path
}

/// `term.read` and `term.read_line` take turns, whoever does the waiting.
#[test]
fn standard_input_is_read_alike() {
    let path = wave("tests/run/input");
    let built = [("alone", path.clone()), ("tasks", with_a_task(&path, "input"))].map(|(how, path)| build(&path, &format!("input-{how}"), &[]).unwrap());
    let ways = [(Path::new(env!("CARGO_BIN_EXE_wave")), vec!["run", path.to_str().unwrap()]), (&built[0], vec![]), (&built[1], vec![])];
    let long = "é".repeat(100_000);
    let cases = [("", "no line\n"), ("one\ntwo\nth\u{0}ree", "one|two\nth\u{0}ree|\n"), ("one\r\n", "one||\n"), ("one", "one||\n"), (&format!("{long}\n{long}\n"), &format!("{long}|{long}\n|\n"))];
    report(ways.iter().flat_map(|(tool, args)| cases.iter().filter_map(move |(input, prints)| {
        let mut child = Command::new(tool).args(args).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        // Whoever does not read all of it has printed something else.
        let _ = child.stdin.take().unwrap().write_all(input.as_bytes());
        let said = child.wait_with_output().unwrap().stdout;
        (said != prints.as_bytes()).then(|| format!("{tool:?} {} bytes: {:?}", input.len(), String::from_utf8_lossy(&said[..said.len().min(80)])))
    })).collect());
}

/// While one task waits for a key the others go on.
#[test]
fn a_program_goes_on_while_nobody_types() {
    let mut child = Command::new(build(&wave("tests/tasks/typed"), "typed", &[]).unwrap()).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    let mut said = std::io::BufReader::new(child.stdout.take().unwrap()).lines().map(Result::unwrap);
    assert_eq!(said.next().unwrap(), "still here");
    child.stdin.take().unwrap().write_all(b"q").unwrap();
    assert_eq!(said.next().unwrap(), "typed q");
    assert!(child.wait().unwrap().success());
}

/// What `tests/run/paths.wave` says of links, which a test has none of: `folder` leads to `d`, `file` to `d/x`, and `lost` to
/// nothing. What is behind a link stays, also where a slash at the end would make a system follow it. Only `save` writes through one.
#[cfg(unix)]
const LINKED: &[(&[&str], &str)] = &[
    (&["remove", "folder", ""], "done"),
    (&["remove", "lost", ""], "done"),
    (&["remove", "folder/", ""], "not_a_directory"),
    (&["unmake", "folder", ""], "not_a_directory"),
    (&["unmake", "folder/", ""], "not_a_directory"),
    (&["rename", "folder", "new"], "done"),
    (&["rename", "folder/", "new"], "not_a_directory"),
    (&["rename", "d", "folder/"], "not_a_directory"),
    (&["rename", "d/x", "folder"], "done"),
    (&["make", "lost", ""], "exists"),
    (&["make", "lost/", ""], "exists"),
    (&["build", "folder", ""], "done"),
    (&["build", "folder/new/a", ""], "done"),
    (&["build", "lost", ""], "exists"),
    (&["build", "lost/new", ""], "exists"),
    (&["save", "folder", ""], "is_a_directory"),
    (&["save", "folder/new", ""], "done"),
    (&["append", "file", ""], "done"),
    (&["append", "folder", ""], "is_a_directory"),
    (&["facts", "lost", ""], "done"),
    (&["behind", "lost", ""], "not_found"),
];

/// Each row of `tests/run/paths.wave` in a real folder, and what there is no simulating of. Its tests do the same in the files
/// of a test. With a task the calls go to helper threads.
#[cfg(unix)]
#[test]
fn a_real_folder_refuses_what_a_test_refuses() {
    use std::os::unix::fs::symlink;
    let root = std::env::temp_dir().join(format!("wave-paths-{}", std::process::id()));
    let mut wrong = vec![];
    for (program, says) in [("tests/run/paths", "\n"), ("tests/run/files_kept_open", "as it should\n")] {
        let path = wave(program);
        let built = [("alone", path.clone()), ("tasks", with_a_task(&path, "beside"))].map(|(how, path)| build(&path, how, &[]).unwrap());
        let ways = [(Path::new(env!("CARGO_BIN_EXE_wave")), vec!["run", path.to_str().unwrap()]), (&built[0], vec![]), (&built[1], vec![])];
        for (tool, before) in ways {
            let mut run = |args: &[&str], says: &str| {
                std::fs::create_dir(&root).unwrap();
                std::fs::create_dir(root.join("d")).unwrap();
                std::fs::write(root.join("d/x"), "").unwrap();
                for (to, name) in [("d", "folder"), ("d/x", "file"), ("gone", "lost")] {
                    symlink(to, root.join(name)).unwrap();
                }
                wrong.extend(wrong_output(Command::new(tool).args(&before).current_dir(&root), &(program, args, says, 0)));
                assert!(root.join("d").is_dir(), "{args:?}");
                std::fs::remove_dir_all(&root).unwrap();
            };
            run(&[], says);
            if program == "tests/run/paths" {
                LINKED.iter().for_each(|(args, says)| run(args, &format!("{says}\n")));
            }
        }
    }
    report(wrong);
}

/// Where any function waits, each is handed the task it runs in, so the C of every program is another. A program that is
/// right without such a function is right with one.
#[test]
fn programs_hold_with_a_task_in_them() {
    let all: Vec<PathBuf> = ["tests/run", "examples"].into_iter().flat_map(programs).filter(|p| !is_later(p) && !has_library(p)).collect();
    all_of(&all, |p| {
        let path = with_a_task(p, "waits");
        let runs = RUNS.iter().chain(BUILT).filter(|run| wave(run.0) == *p);
        let wrong = match build(&path, "tested", &["--tests"]) {
            Ok(program) => Some(output(&mut sanitized(&program))).filter(|(ok, _)| !ok).map(|(_, text)| text),
            Err(text) => Some(text),
        };
        wrong.or_else(|| {
            let mut runs = runs.peekable();
            runs.peek()?;
            match build(&path, "run", &[]) {
                Ok(program) => runs.find_map(|run| wrong_output(&mut sanitized(&program), run)),
                Err(text) => Some(text),
            }
        })
    });
}

/// In `tests/run/text_in_place.wave` a function whose name begins with `made_` needs a text of its own, and no other does. In C
/// such a text is a value kept until its statement ends.
#[test]
fn text_is_made_only_where_it_must_be() {
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join("text_in_place.c");
    let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(wave("tests/run/text_in_place")).arg("-o").arg(&out).arg("--tests"));
    assert!(ok, "{text}");
    let c = std::fs::read_to_string(&out).unwrap();
    let source = std::fs::read_to_string(wave("tests/run/text_in_place")).unwrap();
    let names = source.split("\nfn ").skip(1).filter(|f| ["append(mut ", "term.print("].iter().any(|call| f.split("\n\n").next().unwrap().contains(call))).map(|f| f.split('(').next().unwrap()).filter(|name| *name != "main");
    let wrong = names.filter(|name| {
        let body = c.split(&format!(" {name}$")).find(|part| part.lines().next().unwrap().ends_with(") {")).unwrap_or_else(|| panic!("no C for `{name}`"));
        body.split("\n}\n").next().unwrap().contains(" kept$") != name.starts_with("made_")
    });
    report(wrong.map(String::from).collect());
}

/// `examples/server.wave` with something to ask for that has no end: twelve who do keep nobody else waiting.
#[test]
fn a_server_goes_on_while_answers_take_long() {
    const HELLO: &str = "fn hello(_m: http.message, s: settings) -> http.reply needs { alloc } {";
    let path = copy(&wave("examples/server"), "endless");
    let text = std::fs::read_to_string(&path).unwrap();
    assert!(text.contains(HELLO));
    std::fs::write(&path, text.replace(HELLO, "fn hello(m: http.message, s: settings) -> http.reply needs { alloc } {\n    with _yes = http.value_of(m.head, \"endless\") {\n        var size = 7\n        while size != 0 { size = size * 3 % 1_000_003 }\n    } else { }\n   ")).unwrap();
    let program = build(&path, "endless", &[]).unwrap();
    let mut server = Command::new(program).stdout(Stdio::piped()).stderr(Stdio::null()).spawn().unwrap();
    let mut line = String::new();
    std::io::BufReader::new(server.stdout.as_mut().unwrap()).read_line(&mut line).unwrap();
    let port: u16 = line.trim().strip_prefix("port ").unwrap().parse().unwrap();
    let asks = |more: &str| {
        let mut to = std::net::TcpStream::connect(("127.0.0.1", port)).unwrap();
        to.write_all(format!("GET / HTTP/1.1\r\nHost: a\r\n{more}\r\n").as_bytes()).unwrap();
        to
    };
    let hears = |mut from: std::net::TcpStream| {
        let mut said = [0; 64];
        let n = from.read(&mut said).unwrap();
        String::from_utf8_lossy(&said[..n]).split("\r\n").next().unwrap().to_string()
    };
    let endless: Vec<_> = (0..12).map(|_| asks("Endless: yes\r\n")).collect();
    let good = hears(asks(""));
    // On one thread, one after the other, the last of them would have its answer by now.
    let last = endless.last().unwrap();
    last.set_nonblocking(true).unwrap();
    let waits = last.peek(&mut [0]).is_err();
    last.set_nonblocking(false).unwrap();
    let bad: Vec<_> = endless.into_iter().map(hears).collect();
    server.kill().unwrap();
    server.wait().unwrap();
    assert_eq!((good.as_str(), waits), ("HTTP/1.1 200 OK", true));
    assert!(bad.iter().all(|b| ["HTTP/1.1 500 Internal Server Error", "HTTP/1.1 503 Service Unavailable"].contains(&b.as_str())), "{bad:?}");
}

/// Clang believes `restrict` at the parameters of a function alone, so each loop from one half into the other is one of its own.
#[test]
fn halves_are_told_apart() {
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join("apart.c");
    let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(wave("tests/run/halves_apart")).arg("--tests").arg("-o").arg(&out));
    assert!(ok, "{text}");
    let c = std::fs::read_to_string(&out).unwrap();
    let mut written: Vec<_> = c.lines().filter(|l| l.starts_with("static INLINE inline void apart$")).map(|l| l.matches(" restrict ").count()).collect();
    written.sort();
    assert_eq!(written, [1, 1, 1, 1, 1, 1, 2]);
}

/// What no work of an isolate can reach is the same C as in a program without any.
#[test]
fn only_work_of_isolates_looks_at_the_time() {
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join("looks.c");
    let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(wave("examples/server")).arg("-o").arg(&out));
    assert!(ok, "{text}");
    let c = std::fs::read_to_string(&out).unwrap();
    // `page` is reached through a pointer alone.
    let wrong = [("page", true), ("echo", true), ("main", false), ("serve", false), ("read_request", false)].iter().filter(|(name, looks)| {
        let body = c.split(&format!(" {name}$")).find(|part| part.lines().next().unwrap().ends_with(") {")).unwrap_or_else(|| panic!("no C for `{name}`"));
        let body = body.split("\n}\n").next().unwrap();
        ["WAVE_LOOK", "WAVE_MOST_CALLS"].iter().any(|look| body.contains(look)) != *looks
    });
    report(wrong.map(|w| w.0.to_string()).collect());
}

/// `text` with `whole` in the place of `main`, and a `main` that runs that in an isolate until it comes to its end. With
/// `once` it runs one time.
fn isolated(text: &str, whole: &str, once: bool) -> String {
    let imports: String = ["isolate", "term"].iter().filter(|m| !text.contains(&format!("import {m}\n"))).map(|m| format!("import {m}\n")).collect();
    let text = text.replace("pub fn main(", "fn main(").replace("\nfn main(", "\nfn first_main(");
    let after = if once { "term.print(\"{e}\")\n            return" } else { "continue" };
    format!("{imports}{text}
fn main(args: vec[string]) needs {{ alloc, io.term, io.clock }} {{
    while true {{
        _ = isolate.run(mb(512), sec(100), {whole}) catch e {{
            {after}
        }}
        term.print(\"the end\")
        return
    }}
}}
")
}

/// Programs whose tests are cut off, or whose `main` if they have none, and what those tests may hand on.
const CUT: &[(&str, &str)] = &[
    ("examples/calc", ""),
    ("examples/graph", ""),
    ("examples/hashmap", ""),
    ("examples/jq", "syntax_err | query_err | json_err"),
    ("examples/tally", ""),
    ("examples/usage", "line_err"),
    ("tests/run/memory", ""),
];

/// With WAVE_CUT an isolate traps a bit further on each time it is started. So these programs do what their tests ask for,
/// and stop almost everywhere on the way. All they had must be given back, and the last time they must be right.
#[test]
fn work_can_be_cut_off_anywhere() {
    all_of(CUT, |(name, fails)| {
        let from = wave(name);
        let source = std::fs::read_to_string(&from).unwrap();
        let (mut text, mut whole) = (String::new(), String::from("fn all_tests() needs { alloc } {\n"));
        for (i, part) in source.split("\ntest \"").enumerate() {
            let Some((body, rest)) = part.split_once("\n}\n").filter(|_| i > 0) else {
                text += part;
                continue;
            };
            // What waits is not for an isolate.
            if !body.contains("await") {
                let (fails, caught) = if body.contains("try ") { (format!("fails {fails} "), " catch _ { assert false }") } else { (String::new(), "") };
                text += &format!("\nfn test_{i}() {fails}needs {{ alloc }} {}\n}}\n", &body[body.find("\" {").unwrap() + 2..]);
                whole += &format!("    test_{i}(){caught}\n");
            }
            text += rest;
        }
        let work = if whole.contains("test_") { "all_tests" } else { "first_main" };
        let path = copy(&from, "cut");
        std::fs::write(&path, isolated(&format!("{text}\n{whole}}}\n"), work, false)).unwrap();
        let ends = |mut command: Command| {
            let out = command.env("WAVE_CUT", "1").output().unwrap();
            let (printed, told) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
            let cuts = told.lines().filter(|l| !l.starts_with("    in `")).collect::<Vec<_>>();
            let right = out.status.success() && printed.ends_with("the end\n") && !cuts.is_empty() && cuts.iter().all(|l| l.ends_with("trap: cut off"));
            (!right).then(|| format!("{name}: {:?} {printed} {told}", out.status))
        };
        let mut run = Command::new(env!("CARGO_BIN_EXE_wave"));
        run.arg("run").arg(&path);
        build(&path, "cut", &[]).map_or_else(Some, |program| ends(Command::new(program))).or_else(|| ends(run))
    });
}

/// Every way to stop a program ends an isolate, and the program goes on.
#[test]
fn an_isolate_ends_like_a_program() {
    let from = wave("tests/run/traps");
    let source = std::fs::read_to_string(&from).unwrap();
    let path = copy(&from, "isolated");
    std::fs::write(&path, isolated(&source, "first_main, args", true)).unwrap();
    let program = build(&path, "isolated", &[]).unwrap();
    all_of(&stops(&source), |name| {
        let said = |command: &mut Command| {
            let out = command.arg(name).output().unwrap();
            (out.status.code(), String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).lines().next().map(String::from))
        };
        let (run, built) = (said(Command::new(env!("CARGO_BIN_EXE_wave")).arg("run").arg(&path)), said(&mut Command::new(&program)));
        (run != built || run.0 != Some(0) || !run.1.ends_with("trapped\n")).then(|| format!("{name}: {run:?} and {built:?}"))
    });
}

/// The names that `main` of a program in `tests/run` looks for.
fn stops(source: &str) -> Vec<&str> {
    source.split("name == \"").skip(1).map(|s| s.split('"').next().unwrap()).collect()
}

/// These stop in every way there is, also where several threads run them. Interpreted and compiled, each says the same.
#[test]
fn compiled_programs_trap_like_interpreted_ones() {
    ["tests/run/traps", "tests/run/par_traps", "tests/run/reading", "tests/run/never_below_zero", "tests/run/lifted", "tests/run/pushed_in_loops", "tests/run/cancel_traps"].into_iter().for_each(traps_alike);
}

fn traps_alike(program: &str) {
    let path = wave(program);
    let src = std::fs::read_to_string(&path).unwrap();
    let program = build(&path, "stops", &[]).unwrap();
    all_of(&stops(&src), |name| {
        let said = |command: &mut Command| {
            let out = command.arg(name).output().unwrap();
            (out.status.code(), out.stdout, String::from_utf8_lossy(&out.stderr).lines().next().map(String::from))
        };
        let (run, built) = (said(Command::new(env!("CARGO_BIN_EXE_wave")).arg("run").arg(&path)), said(&mut Command::new(&program)));
        (run != built || run.0 != Some(101)).then(|| format!("{name}: {run:?} and {built:?}"))
    });
}

#[test]
fn what_passes_to_c_and_back_is_checked() {
    let program = build(&wave("tests/run/c_traps"), "c_traps", &[]).unwrap();
    all_of(C_TRAPS, |(name, why)| {
        let out = Command::new(&program).arg(name).output().unwrap();
        let said = String::from_utf8_lossy(&out.stderr);
        (out.status.code() != Some(101) || !said.lines().next().is_some_and(|l| l.ends_with(&format!(": trap: {why}")))).then(|| format!("{name}: {said}"))
    });
}

/// A block of vector code finds the one sum or difference that is too large, for each type and on both sides.
#[test]
fn a_step_over_the_edge_stops_a_block() {
    let program = Path::new(env!("CARGO_TARGET_TMPDIR")).join("block_edges-shipped");
    let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(wave("tests/run/block_edges")).arg("-o").arg(&program));
    assert!(ok, "{text}");
    let runs: Vec<(&str, &str)> = ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64"].into_iter().flat_map(|of| ["up", "down", "low", "across"].map(|how| (of, how))).collect();
    all_of(&runs, |(of, how)| {
        let out = Command::new(&program).args([of, how]).output().unwrap();
        let fits = of.starts_with('u') && ["low", "across"].contains(how);
        (out.status.code() != Some(if fits { 0 } else { 101 })).then(|| format!("{of} {how}: {}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    });
}

/// An interpreter has no C to call, and says so.
#[test]
fn only_compiled_programs_call_c() {
    let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("run").arg(wave("tests/run/calls_c")));
    assert!(!ok && text.contains("`memset` is a C function, and only compiled programs can call C"), "{text}");
}

/// What a mistake in `src/runtime.h` would look like.
const WRONG_NUMBERS: &[(&str, &str)] = &[
    ("s[2] ^= s[0], s[3] ^= s[1],", "s[3] ^= s[1], s[2] ^= s[0], s[2] ^= 0 * s[3], s[1] ^= 1,"),
    ("wave_rotate(s[3], 45)", "wave_rotate(s[3], 44)"),
    ("z ^ z >> 31", "z ^ z >> 30"),
    ("(uint64_t)product < over;", "false;"),
    ("-count % count", "-count % count / 2"),
    (">> 11) * 0x1p-53", ">> 12) * 0x1p-52"),
];

/// `tests/c/rand.c` works the numbers out by itself.
#[test]
fn random_numbers_are_those_of_the_reference() {
    let (path, dir) = (wave("tests/run/random"), Path::new(env!("CARGO_TARGET_TMPDIR")));
    let compile = |from: &Path, to: &Path| {
        let (ok, text) = output(Command::new("clang").args(["-std=gnu11", "-O2", "-w"]).arg(from).arg("-lm").arg("-o").arg(to));
        assert!(ok, "{text}");
        output(&mut Command::new(to))
    };
    let (right, want) = compile(Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/c/rand.c")), &dir.join("rand-reference"));
    assert!(right && want.lines().count() == 85, "{want}");
    assert!(output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("run").arg(&path)) == (true, want.clone()), "the interpreter gives other numbers");
    let c = dir.join("random.c");
    let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(&path).arg("-o").arg(&c));
    assert!(ok, "{text}");
    assert!(compile(&c, &dir.join("random")) == (true, want.clone()), "the compiled program gives other numbers");
    let source = std::fs::read_to_string(&c).unwrap();
    report(WRONG_NUMBERS.iter().filter_map(|(is, wrong)| {
        assert!(source.contains(is), "`{is}` is not there");
        std::fs::write(&c, source.replace(is, wrong)).unwrap();
        (compile(&c, &dir.join("random-wrong")).1 == want).then(|| format!("nobody noticed `{wrong}`"))
    }).collect());
}

/// The allocator alone, and what frees a block in a program.
#[test]
fn memory_is_given_out_once_and_taken_back() {
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/c/alloc.py")).env("WAVE", env!("CARGO_BIN_EXE_wave")));
    assert!(ok, "{text}");
}

/// The runtime of tasks alone: random programs in both lowerings, against a model in Python.
#[test]
fn tasks_take_turns_as_the_model_says() {
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/c/tasks.py")));
    assert!(ok, "{text}");
}

/// What tasks on two threads do to each other, in every order: a model, and mistakes that it notices.
#[test]
fn threads_meet_in_every_order() {
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/c/across.py")));
    assert!(ok, "{text}");
}

/// Libraries, called from C, C++ and Rust by threads that come and go, linked both ways and under the sanitizers.
#[test]
fn other_languages_call_a_library() {
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/lib.py")).env("WAVE", env!("CARGO_BIN_EXE_wave")).env("TMPDIR", env!("CARGO_TARGET_TMPDIR")));
    assert!(ok, "{text}");
}

/// What Python's zlib packs, whole and with single bytes changed: `deflate` takes the same and gives the same.
#[test]
fn what_zlib_packs_is_unpacked() {
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/deflate/packed.py")).env("WAVE", env!("CARGO_BIN_EXE_wave")).env("TMPDIR", env!("CARGO_TARGET_TMPDIR")));
    assert!(ok, "{text}");
}

/// The package around the C of Brotli, against its own tool, with broken data, and that nothing is left over.
#[test]
fn brotli_reads_and_writes_what_its_tool_does() {
    for folder in ["packages/brotli", "tests/brotli"] {
        let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("ci").current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join(folder)));
        assert!(ok, "{text}");
    }
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/brotli/brotli.py")).env("WAVE", env!("CARGO_BIN_EXE_wave")).env("TMPDIR", env!("CARGO_TARGET_TMPDIR")));
    assert!(ok, "{text}");
}

/// The package `tls`, against `openssl` as client and server, and in one program with the OpenSSL of the system.
#[test]
fn tls_talks_with_openssl() {
    for folder in ["packages/tls", "tests/tls"] {
        let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("ci").current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join(folder)));
        assert!(ok, "{text}");
    }
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/tls/tls.py")).env("WAVE", env!("CARGO_BIN_EXE_wave")).env("TMPDIR", env!("CARGO_TARGET_TMPDIR")));
    assert!(ok, "{text}");
}

/// The package `https`, against Go's `crypto/tls` and `net/http` as client and server.
#[test]
fn https_talks_with_go() {
    for folder in ["packages/https", "tests/https"] {
        let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("ci").current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join(folder)));
        assert!(ok, "{text}");
    }
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/https/https.py")).env("WAVE", env!("CARGO_BIN_EXE_wave")).env("TMPDIR", env!("CARGO_TARGET_TMPDIR")));
    assert!(ok, "{text}");
}

/// `websocket` against the clients and the server of node and bun, and with broken frames cut at every byte.
#[test]
fn sockets_talk_with_others() {
    let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("ci").current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/websockets")));
    assert!(ok, "{text}");
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/websockets/sockets.py")).env("WAVE", env!("CARGO_BIN_EXE_wave")).env("TMPDIR", env!("CARGO_TARGET_TMPDIR")));
    assert!(ok, "{text}");
}

/// A mistake put into what reads strangers' bytes, in a copy of the library, costs whoever ran into it and nobody else.
#[test]
fn a_mistake_in_a_reader_costs_one_session() {
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/http/planted.py")).env("WAVE", env!("CARGO_BIN_EXE_wave")).env("TMPDIR", env!("CARGO_TARGET_TMPDIR")));
    assert!(ok, "{text}");
}

/// What `binary`, `lines`, `paths`, `url` and `dates` say to random input is what Python says.
#[test]
fn python_says_the_same() {
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/same/same.py")).env("WAVE", env!("CARGO_BIN_EXE_wave")).env("TMPDIR", env!("CARGO_TARGET_TMPDIR")));
    assert!(ok, "{text}");
}

/// `pattern` gives the matches that RE2 gives, and for random patterns those of Python and, where there is one, of Go.
#[test]
fn patterns_match_as_elsewhere() {
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/pattern/compare.py")).env("WAVE", env!("CARGO_BIN_EXE_wave")).env("TMPDIR", env!("CARGO_TARGET_TMPDIR")));
    assert!(ok, "{text}");
}

/// Lines of `log` that many threads write at once are whole. Where there is a Go, they are also those of its `log/slog`.
#[test]
fn logs_are_whole_and_as_go_writes_them() {
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/log/said.py")).env("WAVE", env!("CARGO_BIN_EXE_wave")).env("TMPDIR", env!("CARGO_TARGET_TMPDIR")));
    assert!(ok, "{text}");
    print!("{text}");
}

/// The module `http` under the sanitizers: broken messages, cut everywhere, and more than fits into its limits. Where there is
/// a Go, whatever it accepts means the same to Go's `net/http`, and each reads what the other writes.
#[test]
fn messages_of_http_mean_one_thing() {
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/http/core.py")).arg("400").env("WAVE", env!("CARGO_BIN_EXE_wave")).env("TMPDIR", env!("CARGO_TARGET_TMPDIR")));
    assert!(ok, "{text}");
    print!("{text}");
}

/// `https` and the WebSocket servers on four cores, under the thread sanitizer.
#[test]
fn tls_and_websockets_use_several_cores() {
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/https/cores.py")).env("WAVE", env!("CARGO_BIN_EXE_wave")).env("TMPDIR", env!("CARGO_TARGET_TMPDIR")));
    assert!(ok, "{text}");
}

/// Messages cut anywhere and with bytes changed, at running servers for HTTP, TLS and WebSockets.
#[test]
fn broken_messages_cost_their_own_connection() {
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/https/broken.py")).env("WAVE", env!("CARGO_BIN_EXE_wave")).env("TMPDIR", env!("CARGO_TARGET_TMPDIR")));
    assert!(ok, "{text}");
}

/// A server on four cores gives a connection to the one with the fewest, and mistakes and its end reach whom they should.
#[test]
fn a_server_uses_several_cores() {
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/http/cores.py")).env("WAVE", env!("CARGO_BIN_EXE_wave")).env("TMPDIR", env!("CARGO_TARGET_TMPDIR")));
    assert!(ok, "{text}");
}

/// Archives that Python and `zip` make are read, those that `zip` of the library makes are read by them, and what is made to deceive is refused.
#[test]
fn archives_say_one_thing_to_all() {
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/zip/archives.py")).env("WAVE", env!("CARGO_BIN_EXE_wave")).env("TMPDIR", env!("CARGO_TARGET_TMPDIR")));
    assert!(ok, "{text}");
}

/// The same for `tar`: Python's `tarfile` and the `tar` of the system.
#[test]
fn tar_archives_say_one_thing_to_all() {
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/tar/archives.py")).env("WAVE", env!("CARGO_BIN_EXE_wave")).env("TMPDIR", env!("CARGO_TARGET_TMPDIR")));
    assert!(ok, "{text}");
}

/// Forms of `curl` and by hand, broken ones beside Go, and what `mime` writes read by others.
#[test]
fn forms_say_one_thing_to_all() {
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/mime/forms.py")).env("WAVE", env!("CARGO_BIN_EXE_wave")).env("TMPDIR", env!("CARGO_TARGET_TMPDIR")));
    assert!(ok, "{text}");
}

/// Values made to deceive in every place of a page, read by Python's `html.parser`, and random templates beside Go.
#[test]
fn no_value_changes_a_page() {
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/template/pages.py")).env("WAVE", env!("CARGO_BIN_EXE_wave")).env("TMPDIR", env!("CARGO_TARGET_TMPDIR")));
    assert!(ok, "{text}");
}

/// Sockets, files and C that waits: programs in both ways, against peers in Python and a driver that answers at random.
#[test]
fn sockets_end_in_every_way() {
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/net.py")).env("WAVE", env!("CARGO_BIN_EXE_wave")).env("TMPDIR", env!("CARGO_TARGET_TMPDIR")));
    assert!(ok, "{text}");
}

/// What a program came to, or nothing if a minute was not enough. Then it is ended.
fn in_a_minute(command: &mut Command) -> Option<std::process::Output> {
    let child = command.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    let pid = child.id().to_string();
    let (says, hears) = std::sync::mpsc::channel();
    let waits = std::thread::spawn(move || says.send(child.wait_with_output().unwrap()));
    let out = hears.recv_timeout(std::time::Duration::from_secs(60)).ok();
    if out.is_none() {
        output(Command::new("kill").args(["-9", &pid]));
    }
    waits.join().unwrap().ok();
    out
}

/// What `tests/net/PROGRAM.wave` says when it stops, by its argument, with a seed or on the real clock. Interpreted and
/// compiled it is the same.
const NET_STOPS: &[(&str, &str, Option<&str>, &str)] = &[
    ("nobody", "connect", Some("0"), "21:23: trap: deadlock: no task can go on, and nothing is left that could wake one\n  the main task, waits in `net.connect` at 21:23\n"),
    ("nobody", "read", Some("0"), "32:38: trap: deadlock: no task can go on, and nothing is left that could wake one\n  the main task, waits in `net.read` at 32:38\n"),
    ("nobody", "read_all", Some("0"), "33:42: trap: deadlock: no task can go on, and nothing is left that could wake one\n  the main task, waits in `net.read_all` at 33:42\n"),
    ("nobody", "write", Some("0"), "34:35: trap: deadlock: no task can go on, and nothing is left that could wake one\n  the main task, waits in `net.write` at 34:35\n"),
    ("nobody", "accept", Some("0"), "43:19: trap: deadlock: no task can go on, and nothing is left that could wake one\n  the main task, waits in `net.read` at 43:19\n  task 1, spawned at 37:18, waits in `net.accept` at 38:31\n"),
    ("nobody", "limit", Some("0"), "35:39: trap: the limit of `net.read_all` is -1 bytes\n"),
    ("nobody", "limit", None, "35:39: trap: the limit of `net.read_all` is -1 bytes\n"),
    ("stuck", "", Some("1"), "16:11: trap: this nursery was cancelled, and its cleanup took more than five seconds\n  the main task, waits in `net.read` at 6:15\n"),
    ("raise", "most", None, "21:25: trap: `most` of a command is -1 bytes\n"),
    ("raise", "most", Some("0"), "21:25: trap: `most` of a command is -1 bytes\n"),
    ("raise", "trap", Some("0"), "21:25: trap: a run with a seed starts no programs, as nothing could make them do the same again\n"),
    // This takes the five seconds.
    ("stuck", "", None, "16:11: trap: this nursery was cancelled, and its cleanup took more than five seconds\n  the main task, waits in `net.read` at 6:15\n"),
];

#[test]
fn what_stops_a_program_with_sockets_is_told() {
    let built = ["nobody", "stuck", "raise"].map(|name| (name, LOWERINGS.map(|(way, how)| build(&wave(&format!("tests/net/{name}")), &format!("stops-{way}"), how).unwrap())));
    let runs: Vec<_> = NET_STOPS.iter().flat_map(|stop| {
        let [machines, threads] = &built.iter().find(|b| b.0 == stop.0).unwrap().1;
        [(stop, None), (stop, Some(machines)), (stop, Some(threads))]
    }).collect();
    all_of(&runs, |((name, arg, seed, wanted), compiled)| {
        let program = wave(&format!("tests/net/{name}"));
        let mut command = match compiled {
            Some(built) => Command::new(built),
            None => Command::new(env!("CARGO_BIN_EXE_wave")),
        };
        match (compiled, seed) {
            (Some(_), Some(seed)) => command.env("WAVE_SEED", seed),
            (Some(_), None) => &mut command,
            (None, Some(seed)) => command.args(["run", "--seed", seed]).arg(&program),
            (None, None) => command.arg("run").arg(&program),
        };
        // The system may drop a connection to this machine before anybody accepts it, and then nobody comes.
        let Some(out) = in_a_minute(command.arg(arg)) else { return Some(format!("{name} {arg}, seed {seed:?}, compiled {compiled:?}: still there after a minute")) };
        (out.status.code() != Some(101) || !why(&out).ends_with(&format!("{name}.wave:{wanted}"))).then(|| format!("{name} {arg}, compiled {compiled:?}: {}", why(&out)))
    });
}

/// A new folder with this script as its `clang`, and the `PATH` that finds it first.
#[cfg(unix)]
fn another_clang(purpose: &str, script: &str) -> (PathBuf, String) {
    use std::os::unix::fs::PermissionsExt;
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(purpose);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let clang = dir.join("clang");
    std::fs::write(&clang, format!("#!/bin/sh\n{script}")).unwrap();
    std::fs::set_permissions(&clang, std::fs::Permissions::from_mode(0o755)).unwrap();
    let path = format!("{}:{}", dir.display(), std::env::var("PATH").unwrap());
    (dir, path)
}

/// Two files of the driver are refused, and the one that comes first in the list is refused last. It alone is told, and
/// nothing stays behind.
#[cfg(unix)]
#[test]
fn a_driver_that_clang_refuses_ends_the_build() {
    let (dir, path) = another_clang("refused-driver", "case \"$*\" in\n*socket.o*) sleep 1; echo no socket >&2; exit 1;;\n*posix.o*) echo no posix >&2; exit 1;;\nesac\n");
    let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).env("PATH", path).arg("build").arg(wave("examples/echo")).arg("-o").arg(dir.join("echo")));
    assert!(!ok && text.contains("no socket\n") && !text.contains("no posix"), "{text}");
    let left: Vec<_> = std::fs::read_dir(&dir).unwrap().map(|file| file.unwrap().file_name()).collect();
    assert_eq!(left, ["clang"]);
}

/// `facts` has nothing to say then, and whoever looks for the cause needs the words of Clang.
#[cfg(unix)]
#[test]
fn facts_show_what_clang_said() {
    let (_, path) = another_clang("refused-facts", "cat > /dev/null; echo no room >&2; exit 3\n");
    let (_, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).env("PATH", path).arg("facts").arg(wave("tests/ask/traps")).arg("traps.own"));
    assert!(text.contains("clang refused the C") && text.contains("exit status: 3:\nno room\n"), "{text}");
}

/// The first line of a program that is correct, but not compiled yet, says what is missing.
#[test]
fn what_is_not_compiled_yet_is_named() {
    all_of(&programs("tests/unbuilt"), |p| {
        let src = std::fs::read_to_string(p).unwrap();
        let why = src.lines().next().unwrap().trim_start_matches("// ");
        // Those of a later version stop one step earlier.
        if why.starts_with("E0001 ") {
            let (_, text) = check(p);
            let said: Vec<&str> = text.lines().filter(|l| !l.starts_with(' ')).collect();
            let right = matches!(said[..], [one] if one.contains(": E0001 not in 0.3: ") && one.ends_with(", and every other check passed"));
            return (!right).then(|| format!("{}: {text}", p.display()));
        }
        let got = build(p, "unbuilt", &[]).err().unwrap_or_default();
        (!got.contains(&format!(": not yet in the C backend: {why}"))).then(|| format!("{}: wanted {why}, got: {got}", p.display()))
    });
}

/// Both ways to compile tasks. Threads are there to be compared with, so only these tests and `tools/fuzz.py` use them.
const LOWERINGS: [(&str, &[&str]); 2] = [("machines", &[]), ("threads", &["--threads"])];

/// A compiled program that also notices a pointer to a variable of a function that has returned, as one that waits does.
fn sanitized(program: &Path) -> Command {
    let mut command = Command::new(program);
    command.env("ASAN_OPTIONS", "detect_stack_use_after_return=1");
    command
}

/// What stops `tests/tasks/deadlocks.wave`, by its argument. The interpreter alone says through which calls a trap came,
/// and has room for fewer tasks and calls: what is in `ONLY_RUN` stops nothing as state machines, and never runs as threads.
const STUCK: &[(&str, &str)] = &[
    ("sender", "23:11: trap: deadlock: no task can go on, and nothing is left that could wake one\n  the main task, waits in a nursery for its tasks at 23:11\n  task 1, spawned at 24:18, waits in `recv` at 14:76; senders are held by the main task, task 1\n  task 2, spawned at 28:18, waits in `recv` at 14:76; senders are held by task 2\n"),
    ("cycle", "14:76: trap: deadlock: no task can go on, and nothing is left that could wake one\n  the main task, waits in `recv` at 14:76; senders are held by the main task\n  task 1, spawned at 39:18, waits in `recv` at 14:76; senders are held by the main task\n"),
    ("full", "16:97: trap: deadlock: no task can go on, and nothing is left that could wake one\n  the main task, waits in `reserve` at 16:97\n"),
    ("signal", "57:21: trap: deadlock: no task can go on, and nothing is left that could wake one\n  the main task, waits in `wait` at 57:21\n"),
    ("slot", "64:47: trap: deadlock: no task can go on, and nothing is left that could wake one\n  the main task, waits in `drain` at 64:47\n"),
    ("loop", "133:5: trap: deadlock: no task can go on, and nothing is left that could wake one\n  the main task, waits in a nursery for its tasks at 133:5\n  task 1, spawned at 133:5, waits in `recv` at 133:52; senders are held by the main task\n  task 2, spawned at 133:5, waits in `recv` at 133:52; senders are held by the main task\n  task 3, spawned at 133:5, waits in `recv` at 133:52; senders are held by the main task\n  task 4, spawned at 133:5, waits in `recv` at 133:52; senders are held by the main task\n"),
    ("cleanup", "85:15: trap: this nursery was cancelled, and its cleanup took more than five seconds\n  the main task, waits in `clock.sleep` at 88:23\n"),
    ("trap", "69:28: trap: 1 / 0 divides by zero\n    in `deep`\n    in `main`\n"),
    ("calls", "80:4: trap: the stack is full: 10000 calls deep, in `down`; `calls` in wave.toml sets how many\n"),
    ("edge", "72:4: trap: the stack is full: 10000 calls deep, in `deeper`; `calls` in wave.toml sets how many\n"),
    ("deep", "112:53: trap: the stacks are full: the tasks that wait are more than 30000 calls deep together\n"),
    ("many", "120:56: trap: too many tasks wait at once: the interpreter has threads for 500\n"),
    ("room", "115:32: trap: a channel has room for at least one item, not for 0\n    in `main`\n"),
    ("time", "118:42: trap: sec(18000000000) in nanoseconds does not fit in `i64`\n    in `main`\n"),
];

const ONLY_RUN: &[&str] = &["deep", "many"];

fn play(program: &str, seed: &str, arg: &str) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_wave")).args(["run", "--seed", seed]).arg(wave(program)).arg(arg).output().unwrap()
}

/// A compiled program, on simulated time and with the order that `run --seed` has.
fn play_built(program: &Path, seed: &str, arg: &str) -> std::process::Output {
    sanitized(program).env("WAVE_SEED", seed).arg(arg).output().unwrap()
}

/// What it says when it stops, without the calls that led there.
fn why(out: &std::process::Output) -> String {
    String::from_utf8_lossy(&out.stderr).lines().filter(|l| !l.starts_with("    in `")).map(|l| format!("{l}\n")).collect()
}

#[test]
fn what_stops_a_program_with_tasks_is_told() {
    let programs = LOWERINGS.map(|(name, how)| (name, build(&wave("tests/tasks/deadlocks"), &format!("stuck-{name}"), how).unwrap()));
    all_of(STUCK, |(how, why_not)| {
        let out = play("tests/tasks/deadlocks", "0", how);
        let said = String::from_utf8_lossy(&out.stderr);
        let right = out.status.code() == Some(101) && out.stdout.is_empty() && said.split_once("deadlocks.wave:").is_some_and(|(_, said)| said == *why_not || ["calls", "edge"].contains(how) && said.starts_with(why_not));
        if !right {
            return Some(format!("{how}: {said}"));
        }
        if ONLY_RUN.contains(how) {
            let (ok, said) = output(sanitized(&programs[0].1).env("WAVE_SEED", "0").arg(how));
            return (!ok).then(|| format!("{how}, compiled: {said}"));
        }
        programs.iter().find_map(|(name, program)| {
            let built = play_built(program, "0", how);
            (built.status.code() != Some(101) || !built.stdout.is_empty() || why(&built) != why(&out)).then(|| format!("{how}, as {name}: {}", why(&built)))
        })
    });
}

/// Programs with tasks that say all they do, and how many orders are tried. Compiled, they count what is never freed.
const PLAYED: &[(&str, u32)] = &[("cut_off", 6), ("given", 6), ("halves", 6), ("heap_frames", 10), ("isolates_ask", 6), ("isolates_take_along", 6), ("isolates_wait", 3), ("limits", 20), ("loopback", 20), ("no_heap", 10), ("nurseries", 20), ("par", 6), ("par_away", 3), ("par_between", 10), ("par_net", 6), ("relay", 100), ("text_in_place", 10), ("typical", 20), ("ways", 10)];

/// What it said of traps in isolates, without the places: the interpreter alone knows where memory ran out.
fn told(out: &std::process::Output) -> Vec<String> {
    why(out).lines().map(|l| l.split_once(": trap: ").map_or(l, |(_, what)| what).to_string()).collect()
}

#[test]
fn compiled_tasks_take_the_same_turns() {
    let all: Vec<_> = PLAYED.iter().flat_map(|p| LOWERINGS.map(|how| (p, how))).collect();
    all_of(&all, |((name, seeds), (purpose, how))| {
        let path = format!("tests/tasks/{name}");
        let program = match build(&wave(&path), &format!("played-{purpose}"), how) {
            Ok(program) => program,
            Err(text) => return Some(text),
        };
        (0..*seeds).map(|n| n.to_string()).find_map(|seed| {
            let (run, built) = (play(&path, &seed, "5"), play_built(&program, &seed, "5"));
            let same = run.status.success() && built.status.code() == run.status.code() && built.stdout == run.stdout && told(&built) == told(&run);
            (!same).then(|| format!("{name}, seed {seed}:\n{}{}\nand as {purpose}:\n{}{}", String::from_utf8_lossy(&run.stdout), why(&run), String::from_utf8_lossy(&built.stdout), why(&built)))
        })
    });
}

/// Two tasks and their messages: in time, and called back while one of them still works.
const RELAY: &str = "\
sent 0
got message 0
sent 1
sent 2
got message 1
sent 3
got message 2
sent 4
producer closed
got message 3
got message 4
consumer closed after 5
ok(unit): 5 of 5
sent 0
got message 0
sent 1
sent 2
got message 1
sent 3
got message 2
sent 4
producer closed
consumer closed after 3
err(timed_out): 3 of 5
";

/// The same seed gives the same run.
#[test]
fn a_seed_always_gives_the_same_run() {
    let said = |seed: &str| {
        let out = play("tests/tasks/relay", seed, "5");
        assert!(out.status.success(), "seed {seed}: {}", String::from_utf8_lossy(&out.stderr));
        out.stdout
    };
    assert_eq!(String::from_utf8_lossy(&said("0")), RELAY);
    let seeds: Vec<String> = (1..=1000).map(|n| n.to_string()).collect();
    let others = std::sync::atomic::AtomicUsize::new(0);
    all_of(&seeds, |seed| {
        let once = said(seed);
        others.fetch_add((once != RELAY.as_bytes()) as usize, std::sync::atomic::Ordering::SeqCst);
        (once != said(seed)).then(|| format!("seed {seed} gives two runs"))
    });
    assert!(others.into_inner() > 0, "no seed changes the order");
}

/// Also bytes that are no text, names that no variable can have, and a name that begins like another.
#[cfg(unix)]
#[test]
fn the_environment_is_read_alike() {
    use std::os::unix::ffi::OsStrExt;
    let path = wave("tests/run/environment");
    let program = build(&path, "environment", &[]).unwrap();
    let run = ("environment", &["AB", "A", "EMPTY", "RAW", "NONE", "", "A=1", "É"][..], "AB is 2\nA is 1=x\nEMPTY is \nRAW is not_text\nno NONE\nno \nno A=1\nÉ is ü\n", 0);
    let set = |command: &mut Command| {
        command.envs([("AB", "2"), ("A", "1=x"), ("EMPTY", ""), ("É", "ü")]).env_remove("NONE").env("RAW", std::ffi::OsStr::from_bytes(b"\xff"));
        wrong_output(command, &run)
    };
    let mut seeded = Command::new(env!("CARGO_BIN_EXE_wave"));
    report([set(Command::new(env!("CARGO_BIN_EXE_wave")).arg("run").arg(&path)), set(seeded.args(["run", "--seed", "3"]).arg(&path)), set(&mut Command::new(&program)), set(Command::new(&program).env("WAVE_SEED", "3"))].into_iter().flatten().collect());
}

/// Names of files are the only text from outside that need not be UTF-8, so a program that takes one as an argument says what is wrong.
#[cfg(unix)]
#[test]
fn an_argument_that_is_no_text_ends_the_program() {
    use std::os::unix::ffi::OsStrExt;
    let path = wave("examples/words");
    let raw = std::ffi::OsStr::from_bytes(b"a\xff");
    let built = build(&path, "raw", &[]).unwrap();
    let ways = [(Command::new(env!("CARGO_BIN_EXE_wave")).arg("run").arg(&path).arg(raw).output(), 3), (Command::new(built).arg(raw).output(), 1)];
    for (out, place) in ways {
        let out = out.unwrap();
        assert_eq!((String::from_utf8_lossy(&out.stderr).trim(), out.status.code()), (format!("argument {place} is not text").as_str(), Some(2)));
    }
}

/// The date is that of the computer. Where time is simulated it begins at 0, or no run could be repeated.
#[test]
fn the_date_is_read_alike() {
    let path = wave("tests/run/moments");
    let program = build(&path, "date", &[]).unwrap();
    let interpreted = |options: &[&str]| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_wave"));
        command.args(options).arg(&path);
        command
    };
    let mut seeded = Command::new(&program);
    seeded.env("WAVE_SEED", "3");
    let played = "clock.moment(seconds: 0, nanos: 0) clock.moment(seconds: 0, nanos: 20000000)\n";
    let ways = [(interpreted(&["run"]), "true\n"), (Command::new(&program), "true\n"), (interpreted(&["run", "--seed", "3"]), played), (seeded, played)];
    report(ways.into_iter().filter_map(|(mut command, prints)| wrong_output(&mut command, &("date", &[], prints, 0))).collect());
}

/// On simulated time a secret is the seed's, and otherwise nobody's. Why a run stops is the same in every way.
#[test]
fn secret_numbers_are_the_seeds_or_nobodys() {
    let (path, program) = (wave("tests/options/secrets"), build(&wave("tests/options/secrets"), "secrets", &[]).unwrap());
    let run = |seed: Option<&str>, args: &[&str]| {
        let options = seed.map_or(vec!["run"], |n| vec!["run", "--seed", n]);
        let mut compiled = Command::new(&program);
        seed.map(|n| compiled.env("WAVE_SEED", n));
        let first = |(ok, text): (bool, String)| (ok, text.lines().next().unwrap().to_string());
        [first(output(Command::new(env!("CARGO_BIN_EXE_wave")).args(options).arg(&path).args(args))), first(output(compiled.args(args)))]
    };
    for args in [["bytes", "11"], ["range", "1000000000000"]] {
        let [a, b] = run(Some("9"), &args);
        assert!(a.0 && a == b, "{a:?} and {b:?}");
        assert_eq!([a.clone(), b], run(Some("9"), &args));
        assert_ne!(a, run(Some("10"), &args)[0]);
        let real = [run(None, &args), run(None, &args)].concat();
        assert!(real.iter().enumerate().all(|(i, x)| x.0 && *x != a && !real[..i].contains(x)), "{real:?}");
    }
    for (args, why) in [(["bytes", "-1"], "there are no -1 bytes"), (["range", "0"], "no number is at least 0 and less than 0")] {
        assert!([None, Some("9")].iter().flat_map(|seed| run(*seed, &args)).all(|x| !x.0 && x.1.ends_with(&format!(": trap: {why}"))), "{args:?}");
    }
}

/// A shipped program must have no way to make its secrets known before, so `WAVE_SEED` is nothing to it. With the
/// `#ifdef` taken away the same C must be caught.
#[test]
fn a_shipped_program_takes_no_seed_for_its_secrets() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let ship = |name: &str| {
        let out = dir.join(name);
        let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(wave("tests/options/secrets")).arg("-o").arg(&out));
        assert!(ok, "{text}");
        out
    };
    let differ = |program: &Path| {
        let secret = || output(Command::new(program).env("WAVE_SEED", "5").args(["bytes", "16"]));
        let (a, b) = (secret(), secret());
        assert!(a.0 && b.0, "{} and {}", a.1, b.1);
        a.1 != b.1
    };
    assert!(differ(&ship("secrets-shipped")), "a shipped program takes its secrets from `WAVE_SEED`");
    let (c, wrong) = (ship("secrets-open.c"), dir.join("secrets-open"));
    let (source, guard) = (std::fs::read_to_string(&c).unwrap(), "#ifdef WAVE_CHECKED\n  const char *seed");
    assert_eq!(source.matches(guard).count(), 1);
    std::fs::write(&c, source.replace(guard, "#if 1\n  const char *seed")).unwrap();
    let (ok, text) = output(Command::new("clang").args(["-std=gnu11", "-O2", "-w"]).arg(&c).arg("-lm").arg("-o").arg(&wrong));
    assert!(ok, "{text}");
    assert!(!differ(&wrong), "nobody noticed that the seed is open to all");
}

/// Frames so large that the stack ends before the 10,000th call. The sanitizers have an answer of their own to that, so
/// this one goes without, and only macOS keeps the names that the fault is looked up by. The stack is a small one, since
/// such frames touch all of it.
#[test]
fn a_full_stack_names_a_function() {
    let driver = concat!(env!("CARGO_MANIFEST_DIR"), "/vendor/libratev");
    let parts: &[&str] = if cfg!(target_os = "linux") { &["common", "socket", "posix", "version", "epoll", "uring"] } else { &["common", "socket", "posix", "version", "kqueue"] };
    for (name, line, prints) in [("large_frames", 8, Some("so far\n")), ("par_large_frames", 5, Some("")), ("child_large_frames", 7, None)] {
        let (path, out) = (wave(&format!("tests/run/{name}")), Path::new(env!("CARGO_TARGET_TMPDIR")).join(name));
        let c = out.with_extension("c");
        let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(&path).arg("-o").arg(&c));
        assert!(ok, "{text}");
        let how = ["-std=gnu11", "-O2", "-w", "-fstack-clash-protection", "-DWAVE_STACK=((size_t)32<<20)"];
        let (ok, text) = output(Command::new("clang").args(how).arg(&c).args(parts.iter().filter(|_| prints.is_none()).map(|part| format!("{driver}/{part}.c"))).arg("-lm").arg("-o").arg(&out));
        assert!(ok, "{text}");
        let ran = Command::new(&out).output().unwrap();
        let said = String::from_utf8_lossy(&ran.stdout);
        // It says the number of its child, which ends with it.
        if prints.is_none() {
            assert!(said.trim().parse::<u32>().is_ok(), "{said}");
            assert!(!output(Command::new("ps").args(["-p", said.trim()])).0, "the child {said} goes on");
        }
        let place = if cfg!(target_os = "macos") { (format!(":{line}:4"), ", in `deep`") } else { (String::new(), "") };
        let want = format!("{}{}: trap: the stack is full{}\n", path.display(), place.0, place.1);
        assert_eq!((ran.status.code(), said.as_ref(), String::from_utf8_lossy(&ran.stderr).into_owned()), (Some(101), prints.unwrap_or(&said), want));
    }
}

/// The interpreter counts what the frames hold before anything fills them, and what an example takes as it goes.
#[test]
fn the_interpreter_does_not_take_all_memory() {
    let run = |todo: &str, name: &str, most: &str| output(Command::new(env!("CARGO_BIN_EXE_wave")).env("WAVE_MEMORY", most).arg(todo).arg(wave(&format!("tests/options/{name}"))));
    let (_, text) = run("run", "stack", "512");
    assert!(text.contains("stack.wave:2:4: trap: the stack is full, in `deep`\n"), "{text}");
    let (ok, text) = run("check", "memory", "4");
    assert!(!ok && text.contains("out of memory: this holds more than 4 MiB, and `WAVE_MEMORY=8` would allow more"), "{text}");
    let (ok, text) = run("check", "memory", "64");
    assert!(ok, "{text}");
}

/// Without room for the stacks of all helpers, or of any, the others do the work. macOS has no such limit.
#[test]
#[cfg(target_os = "linux")]
fn a_loop_does_with_the_helpers_it_can_get() {
    let (path, out) = (wave("tests/run/par_for"), Path::new(env!("CARGO_TARGET_TMPDIR")).join("par_for-few"));
    let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(&path).arg("-o").arg(&out));
    assert!(ok, "{text}");
    let (_, _, prints, _) = RUNS.iter().find(|run| run.0 == "tests/run/par_for").unwrap();
    // In KiB. A stack takes 1 GiB, and the program has one itself.
    for limit in [5 << 18, 10 << 18] {
        let ran = Command::new("sh").arg("-c").arg(format!("ulimit -v {limit} && exec \"$0\"")).arg(&out).output().unwrap();
        assert_eq!((ran.status.code(), String::from_utf8_lossy(&ran.stdout).as_ref(), String::from_utf8_lossy(&ran.stderr).as_ref()), (Some(0), *prints, ""), "{limit}");
    }
}

/// A thread that has tasks holds two open files on Linux and one on macOS. Where there are few, fewer threads do the work, and without any it is told.
#[test]
fn a_program_does_with_the_files_it_may_open() {
    let (path, out) = (wave("tests/tasks/par_await"), Path::new(env!("CARGO_TARGET_TMPDIR")).join("par_await-few"));
    let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(&path).arg("-o").arg(&out));
    assert!(ok, "{text}");
    let none = format!("{}: trap: the system refused what tasks need to wait for files, sockets and other threads: Too many open files. `ulimit -n` says how many this program may have open, and can allow more\n", path.display());
    // Three are open already, and the system opens one more for a moment to load the program. That is all macOS needs.
    let four = if cfg!(target_os = "macos") { (4, 0, "8064\n", "") } else { (4, 101, "", none.as_str()) };
    for (files, code, prints, says) in [four, (8, 0, "8064\n", "")] {
        let ran = Command::new("sh").arg("-c").arg(format!("ulimit -n {files} && exec \"$0\"")).arg(&out).output().unwrap();
        let told = String::from_utf8_lossy(&ran.stderr);
        assert_eq!((ran.status.code(), String::from_utf8_lossy(&ran.stdout).as_ref(), told.as_ref()), (Some(code), prints, says), "{files}");
    }
    // Seven threads would leave too few for the sockets of the items, which a machine with fewer cores never shows.
    let (path, out) = (wave("tests/tasks/par_files"), Path::new(env!("CARGO_TARGET_TMPDIR")).join("par_files-few"));
    let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(&path).arg("-o").arg(&out));
    assert!(ok, "{text}");
    let ran = output(Command::new("sh").arg("-c").arg("ulimit -n 16 && exec \"$0\"").arg(&out));
    assert_eq!(ran, (true, "7 of 7 have one\n".into()));
}

/// Each list of processors, and the widest vectors in its code.
const CPUS: &[(&str, &str)] = &[("x86-64", "xmm"), ("x86-64-v3", "ymm"), ("x86-64-v4", "zmm"), ("x86-64-v4,x86-64,x86-64-v3", "zmm")];

/// `tests/run/lanes.wave` prints the same whatever width its loops run at. What this machine cannot build or run is said.
#[test]
fn code_for_every_processor_gives_the_same_bits() {
    let path = wave("tests/run/lanes");
    let (ok, want) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("run").arg(&path));
    assert!(ok, "{want}");
    let built = |cpus: &[&str], name: &str| {
        let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("lanes-{name}"));
        let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(&path).arg("-o").arg(&out).args(cpus));
        if ok { Ok(out) } else { Err(text) }
    };
    assert_eq!(output(&mut Command::new(built(&[], "usual").unwrap())), (true, want.clone()));
    for (list, widest) in CPUS {
        let program = match built(&["--cpu", list], list) {
            Err(why) if why.contains("cannot build for") => return eprintln!("skipped, not even compiled: {why}"),
            built => built.unwrap(),
        };
        let code = output(Command::new("objdump").arg("-d").arg(&program)).1;
        let used = ["zmm", "ymm", "xmm"].into_iter().find(|w| code.contains(&format!("%{w}")));
        assert_eq!(used, Some(*widest), "{list}");
        assert!(!["vfmadd", "vfmsub", "vfnmadd", "vfnmsub"].iter().any(|fused| code.contains(fused)), "{list} rounds once where it must round twice");
        match Command::new(&program).output() {
            Err(why) => eprintln!("compiled for {list} and not run: {why}"),
            Ok(ran) if ran.status.code() == Some(2) => eprintln!("compiled for {list} and not run: {}", String::from_utf8_lossy(&ran.stderr).trim_end()),
            Ok(ran) => assert_eq!(String::from_utf8_lossy(&ran.stdout), want, "{list}"),
        }
    }
}

/// `build` with these words is refused, and says why.
const CPU_WORDS: &[(&[&str], &str)] = &[
    (&["--cpu", "pentium"], "`pentium` is not a processor to build for. There are x86-64-v4, x86-64-v3, x86-64"),
    (&["--cpu", "x86-64-v3,"], "`` is not a processor to build for"),
    (&["--cpu", "x86-64-v3", "-o", "never.c"], "the C is the same for every processor"),
];

#[test]
fn only_known_processors_are_built_for() {
    for (words, why) in CPU_WORDS {
        let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(wave("tests/run/lanes")).args(*words));
        assert!(!ok && text.contains(why), "{words:?}: {text}");
    }
}
