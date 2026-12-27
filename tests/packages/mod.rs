//! Packages: what `wave.toml` says of one, what it may do and show, and what it uses.

use super::*;

mod fetched;
mod promised;
mod server;
mod updated;
mod vouched;

const HERE: &str = "tests/packages";

fn here(of: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(HERE).join(of)
}

/// The package in a folder of a test: the one called `app`, or the folder itself.
fn package(folder: &Path) -> PathBuf {
    let app = folder.join("app");
    if app.is_dir() { app } else { folder.into() }
}

fn folders(of: &str) -> Vec<PathBuf> {
    let mut found: Vec<PathBuf> = std::fs::read_dir(here(of)).unwrap().map(|f| package(&f.unwrap().path())).collect();
    found.sort();
    found
}

/// The second word of the settings, and the others say why.
fn code(toml: &Path) -> String {
    std::fs::read_to_string(toml).unwrap().split_whitespace().nth(1).unwrap().to_string()
}

pub fn codes() -> Vec<String> {
    let settings = c::listed("tests/packages/settings", "toml");
    folders("cases").iter().chain(&folders("built")).map(|f| f.join("wave.toml")).chain(settings).map(|p| code(&p)).collect()
}

/// The packages that `explain` calls fine, which they are.
pub fn explained() -> Vec<PathBuf> {
    let all = std::fs::read_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/explain")).unwrap().map(|f| f.unwrap().path().join("wave.toml"));
    all.filter(|p| p.is_file()).inspect(|p| assert_eq!(wave_in(p.parent().unwrap(), &["check"]), (true, String::new()), "{}", p.display())).collect()
}

/// `wave` in a folder, as somebody would start it who works there.
fn wave_in(folder: &Path, words: &[&str]) -> (bool, String) {
    output(Command::new(env!("CARGO_BIN_EXE_wave")).args(words).current_dir(folder))
}

/// Only the first finding is about the mistake.
fn right(want: &str, (ok, text): &(bool, String)) -> bool {
    if want == "nothing" { *ok && text.is_empty() } else { !ok && text.lines().next().is_some_and(|l| l.contains(&format!(": {want} "))) }
}

#[test]
fn packages_are_checked_as_a_whole() {
    all_of(&folders("cases"), |folder| {
        let (want, got) = (code(&folder.join("wave.toml")), wave_in(folder, &["check"]));
        (!right(&want, &got)).then(|| format!("{}: wanted {want}, got: {}", folder.display(), got.1))
    });
}

/// Beside each lies the same package, and around it are others to depend on.
#[test]
fn settings_of_packages_are_read() {
    let around = Path::new(env!("CARGO_TARGET_TMPDIR")).join("packages");
    let _ = std::fs::remove_dir_all(&around);
    all_of(&c::listed("tests/packages/settings", "toml"), |toml| {
        let place = around.join(toml.file_stem().unwrap());
        copy_all(&here("settings/around"), &place);
        std::fs::copy(toml, place.join("folder/wave.toml")).unwrap();
        let (want, got) = (code(toml), wave_in(&place.join("folder"), &["check"]));
        (!right(&want, &got)).then(|| format!("{}: wanted {want}, got: {}", toml.display(), got.1))
    });
}

/// The same trap, interpreted and compiled, at the number that the program says and not at the usual one.
#[test]
fn a_full_stack_names_the_setting() {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("full-stack");
    let _ = std::fs::remove_dir_all(&folder);
    copy_all(&here("cases/calls_said"), &folder);
    let main = folder.join("app/main.wave");
    std::fs::write(&main, std::fs::read_to_string(&main).unwrap().replace("{deep.down(40000)}", "{deep.down(60000)}")).unwrap();
    let out = folder.join("full");
    let interpreted = wave_in(&folder.join("app"), &["run"]);
    let built = wave_in(&folder.join("app"), &["build", "-o", out.to_str().unwrap()]);
    assert!(built.0, "{}", built.1);
    let compiled = output(&mut Command::new(&out));
    let wrong = [interpreted, compiled].iter().filter(|(ok, text)| *ok || !text.contains("trap: the stack is full: 50000 calls deep, in `down`; `calls` in wave.toml sets how many")).map(|(_, text)| text.clone()).collect();
    report(wrong);
}

/// Where a finding is, what it says, and what to do about it.
#[test]
fn findings_of_packages_say_what_to_do() {
    const ROWS: &[(&str, &[&str])] = &[
        ("ceiling_own", &["load.wave:3:23: E0550 `io.term` is above the ceiling of `app`: main.main -> load.told -> term.print (in `told`)",
            "    fix: find a way without it, or ask the owner to add \"io.term\" to `needs` of `[package]`"]),
        ("ceiling_granted", &["    fix: only the owner of the program may allow it: add \"io.term\" to `needs` of `say`, under `[deps]` in `wave.toml`"]),
        ("ceiling_broken", &["    fix: `say` breaks its own word, so no setting here helps; use another version of it, and tell its author"]),
        ("ceiling_along", &["    fix: only the owner of the program may allow it: add \"io.term\" to `needs` of `greet`, which brings `say` along, under `[deps]` in `wave.toml`"]),
        ("majors_mixed", &["main.wave:7:28: E0110 expected `codec@1.codec`, found `codec@2.codec` (in `main`)"]),
        ("module_private", &["    fix: it shows `say`"]),
        ("shows_hidden", &["    fix: add \"say.inner\" to `public` in `wave.toml`, or move the type into `say`"]),
        ("error_in_dependency", &["    fix: this is in the package `say`, which is not changed from here"]),
        ("circle", &["../two/wave.toml:8:1: E0901 these packages use each other in a circle: `one` uses `two` uses `one`"]),
        ("module_unknown", &["    fix: a module is looked for from the folder of the package; another package has to stand in `[deps]` of `wave.toml`"]),
    ];
    let wrong = ROWS.iter().flat_map(|(name, lines)| {
        let text = wave_in(&package(&here("cases").join(name)), &["check"]).1;
        lines.iter().filter(|l| !text.lines().any(|t| t == **l)).map(|l| format!("{name} does not show `{l}`:\n{text}")).collect::<Vec<_>>()
    });
    report(wrong.collect());
}

/// Interpreted and compiled, whole and in pieces, and with C where the program calls some.
#[test]
fn packages_run_and_are_built() {
    const ROWS: &[(&str, &str)] = &[
        ("cases/tool_and_front", "42\n"), ("cases/ceiling_covers", "hello\n"), ("cases/two_majors", "101 320 1000\n"), ("cases/calls_said", "40000\n"),
        ("built/c_of_two", "3 5\n"), ("built/c_of_system", "1.0 3.0\n"), ("built/c_twice", ""), ("built/c_same_name", ""),
        ("built/assembly", "16777216 77\n"),
    ];
    all_of(&ROWS.iter().flat_map(|r| [(r, &["--sanitize"][..]), (r, &["--sanitize", "--pieces"])]).collect::<Vec<_>>(), |((case, prints), how)| {
        let folder = package(&here(case));
        let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("package-{}-{}", case.replace('/', "-"), how.len()));
        let (want, built) = (code(&folder.join("wave.toml")), wave_in(&folder, &[&["build", "-o", out.to_str().unwrap()], *how].concat()));
        if !right(&want, &built) {
            return Some(format!("{case}: wanted {want}, got: {}", built.1));
        }
        let interpreted = (!case.starts_with("built")).then(|| wave_in(&folder, &["run"]));
        let compiled = (want == "nothing").then(|| output(&mut Command::new(&out)));
        [interpreted, compiled].into_iter().flatten().find(|(ok, text)| !ok || text != *prints).map(|(_, text)| format!("{case}: {text}"))
    });
}

/// The rules are the same in a dependency. Its examples, tests and contracts are not tried, and what clashes with a name in
/// the first file does not clash there.
#[test]
fn a_dependency_is_checked_like_a_program() {
    let all: Vec<PathBuf> = ["tests/reject", "tests/run", "tests/tasks"].into_iter().flat_map(programs).filter(|p| !several(p) && !FIRST_ONLY.contains(&p.file_stem().unwrap().to_str().unwrap())).collect();
    all_of(&all, |p| {
        let name = p.file_stem().unwrap().to_str().unwrap();
        let place = emptied("as_package", p);
        std::fs::create_dir_all(place.join("it")).unwrap();
        std::fs::create_dir_all(place.join("app")).unwrap();
        std::fs::copy(p, place.join("it").join(p.file_name().unwrap())).unwrap();
        let settings = |name: &str| format!("[package]\nname = \"{name}\"\nversion = \"1.0.0\"\ntoolchain = \"0.3\"\nneeds = [\"alloc\", \"suspend\", \"par\", \"lock\", \"io\", \"ffi\"]\n");
        std::fs::write(place.join("it/wave.toml"), settings(name)).unwrap();
        std::fs::write(place.join("app/wave.toml"), settings("app") + &format!("[deps]\n{name} = {{ path = \"../it\", needs = [\"alloc\", \"suspend\", \"par\", \"lock\", \"io\", \"ffi\"] }}\n")).unwrap();
        std::fs::write(place.join("app/main.wave"), format!("import {name}\n")).unwrap();
        let found = |(_, text): (bool, String), of_app: bool| {
            let records = text.lines().map(|l| Json::read(l).unwrap_or_else(|| panic!("{name}: {l}")));
            let records = records.filter(|r| r.str("code").unwrap().starts_with('E') && !r.str("code").unwrap().starts_with("E061") && (!of_app || r.get("package").is_some()));
            records.map(|r| format!("{:?} {:?}", r.get("display").unwrap().get("line"), r.str("code"))).collect::<Vec<_>>()
        };
        let alone = found(output(Command::new(env!("CARGO_BIN_EXE_wave")).args(["check", "--json"]).arg(p)), false);
        let got = found(wave_in(&place.join("app"), &["check", "--json"]), true);
        (alone != got).then(|| format!("{name}: {alone:?}\nas a dependency: {got:?}"))
    });
}

/// A change belongs to one package: `--fix` and `edit` leave every other as it is.
#[test]
fn only_the_package_itself_is_changed() {
    let place = Path::new(env!("CARGO_TARGET_TMPDIR")).join("package-fix");
    let _ = std::fs::remove_dir_all(&place);
    copy_all(&here("cases/error_in_dependency"), &place);
    std::fs::write(place.join("app/main.wave"), "import say\nimport fs\nfn main() needs {  } { _ = say.two() }\n").unwrap();
    std::fs::write(place.join("say/say.wave"), "import fs\npub fn two( ) -> i64 { 2 }\n").unwrap();
    assert!(wave_in(&place.join("app"), &["check", "--fix"]) == (true, String::new()));
    assert_eq!(std::fs::read_to_string(place.join("app/main.wave")).unwrap(), "import say\nfn main() { _ = say.two() }\n");
    assert_eq!(std::fs::read_to_string(place.join("say/say.wave")).unwrap(), "import fs\npub fn two( ) -> i64 { 2 }\n");
    let main = place.join("app/main.wave");
    let context = Json::read(&output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("context").arg(&main).arg("say@1.two")).1).unwrap();
    let request = map([("base", context.get("base").unwrap().clone()), ("ops", list([map([("op", text("replace_body")), ("def", text("say@1.two")), ("expect", context.get("hash").unwrap().clone()), ("text", text("3"))])]))]);
    let reply = edit(&main, &request.to_string());
    assert!(reply.str("why").is_some_and(|w| w.contains("another package")), "{reply}");
}

/// What `wave new` makes is right from the start, and nothing that is there is written over.
#[test]
fn a_new_package_checks_and_runs() {
    let place = Path::new(env!("CARGO_TARGET_TMPDIR")).join("package-new");
    let _ = std::fs::remove_dir_all(&place);
    std::fs::create_dir_all(place.join("taken")).unwrap();
    // The words behind `new`, and what `run` prints then, or a part of why nothing was made.
    const ROWS: &[(&[&str], Result<&str, &str>)] = &[
        (&["shop"], Ok("hello, shop\n")), (&["kit", "--lib"], Ok("")), (&["mine", "--from", "kit"], Ok("2\n")),
        (&["copied", "--from", "tool", "--example", "large"], Ok("")), (&["other", "--from", "tool"], Err("with `--example`: large, show")),
        (&["none", "--from", "shop"], Err("others can import")), (&["none", "--from", "nowhere"], Err("others can import")),
        (&["taken"], Err("there already")), (&["Shop"], Err("no name")), (&["fs"], Err("module of the library")), (&["main"], Err("where a program starts")),
    ];
    copy_all(&here("cases/tool_and_front"), &place.join("tool"));
    for (words, want) in ROWS {
        let (ok, said) = wave_in(&place, &[&["new"], *words].concat());
        match want {
            Err(why) => assert!(!ok && said.contains(why), "{words:?}: {said}"),
            Ok(prints) => {
                assert!(ok, "{words:?}: {said}");
                let made = place.join(words[0]);
                assert_eq!(wave_in(&made, &["check"]), (true, String::new()), "{words:?}");
                assert_eq!(wave_in(&made, &["check", "--fix"]), (true, String::new()), "{words:?}");
                if !words.contains(&"--lib") {
                    assert_eq!(wave_in(&made, &["run"]), (true, prints.to_string()), "{words:?}");
                    assert!(wave_in(&made, &["build"]).0 && made.join("out").is_dir());
                }
            }
        }
    }
    let settings = std::fs::read_to_string(place.join("mine/wave.toml")).unwrap();
    assert!(settings.contains("needs = [\"alloc\", \"io.term\"]") && settings.contains("kit = { path = \"../kit\", version = \"0.1.0\", needs = [] }"), "{settings}");
    assert!(!place.join("none").exists());
}

/// Each file is told of once, by its name, and what is quoted from another package says so.
#[test]
fn records_of_a_package_name_every_file() {
    let (_, text) = wave_in(&package(&here("cases/error_in_dependency")), &["check", "--json"]);
    let records: Vec<Json> = text.lines().map(|l| Json::read(l).unwrap()).collect();
    assert_eq!(records.len(), 1, "{text}");
    assert_eq!(records[0].str("package"), Some("say 1.0.0"));
    let (_, text) = wave_in(&here("cases/file_beside"), &["check", "--json"]);
    assert_eq!(Json::read(&text).unwrap().get("display").unwrap().str("file"), Some("later/on.wave"));
}
