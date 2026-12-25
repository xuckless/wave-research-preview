//! `wave new`: a folder with a package that checks and runs, or one that begins with an example of another package.

use crate::ast::{FnDef, ItemKind};
use crate::package::{MAIN, file_of, joined, named, toolchain};
use crate::project::{EXAMPLES, OUT, Project, files};
use crate::settings::FILE;
use crate::source::Source;
use crate::types::has;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// What a new package has, by the path of each file. `NAME` is its name.
type Files = Vec<(String, String)>;

const PROGRAM: &[(&str, &str)] = &[
    ("main.wave", "import term\n\nfn greeting(name: str) -> string needs { alloc } {\n    \"hello, {name}\"\n}\n\nfn main() needs { alloc, io.term } {\n    term.print(greeting(\"NAME\"))\n}\n\ntest \"greeting\" {\n    assert greeting(\"you\") == \"hello, you\"\n}\n"),
];
const LIBRARY: &[(&str, &str)] = &[
    ("NAME.wave", "// What others get with `import NAME`.\npub fn larger(a: i64, b: i64) -> i64 needs {}\n    ensures result >= a and result >= b\n    example larger(2, 3) == 3\n{\n    if a > b { a } else { b }\n}\n\ntest \"the same twice\" {\n    assert larger(4, 4) == 4\n}\n"),
    ("examples/show.wave", "import NAME\nimport term\n\nfn main() needs { alloc, io.term } {\n    term.print(\"{NAME.larger(1, 2)}\")\n}\n"),
];

#[derive(Default)]
pub struct New<'a> {
    pub name: &'a str,
    pub library: bool,
    /// The package whose example it begins with, and which one where there are several.
    pub from: Option<&'a str>,
    pub example: Option<&'a str>,
}

impl<'a> New<'a> {
    pub fn read(mut words: &[&'a str]) -> Option<New<'a>> {
        let mut new = New::default();
        while let [word, rest @ ..] = words {
            words = rest;
            match (*word, rest) {
                ("--lib", _) => new.library = true,
                ("--from", [from, rest @ ..]) => (new.from, words) = (Some(*from), rest),
                ("--example", [example, rest @ ..]) => (new.example, words) = (Some(*example), rest),
                (name, _) if new.name.is_empty() && !name.starts_with('-') => new.name = name,
                _ => return None,
            }
        }
        // An example is a program.
        (!new.name.is_empty() && !(new.library && new.from.is_some()) && (new.from.is_some() || new.example.is_none())).then_some(new)
    }
}

/// Makes it, and says what was made, or why nothing was.
pub fn new(new: &New) -> Result<String, String> {
    named(new.name)?;
    if new.name == MAIN {
        return Err(format!("`{MAIN}.wave` is where a program starts, so no package is called `{MAIN}`"));
    }
    if Path::new(new.name).exists() {
        return Err(format!("`{}` is there already, and nothing was changed", new.name));
    }
    let plain = |all: &[(&str, &str)], needs: &str| {
        let settings = (FILE.to_string(), about(new.name, needs));
        [settings].into_iter().chain(all.iter().map(|(p, t)| (p.replace("NAME", new.name), t.replace("NAME", new.name)))).collect::<Files>()
    };
    let (mut all, more) = match new.from {
        Some(package) => example_of(new.name, package, new.example)?,
        None if new.library => (plain(LIBRARY, "[]"), String::new()),
        None => (plain(PROGRAM, "[\"alloc\", \"io.term\"]"), String::new()),
    };
    all.push((".gitignore".into(), format!("{OUT}/\n")));
    for (path, text) in &all {
        let path = Path::new(new.name).join(path);
        std::fs::create_dir_all(path.parent().unwrap()).and_then(|()| std::fs::write(&path, text)).map_err(|e| format!("{}: {e}", path.display()))?;
    }
    let next = if new.library { "`wave check`" } else { "`wave check` and `wave run`" };
    Ok(format!("`{}` is a new package{more}. In its folder go on with {next}", new.name))
}

fn about(name: &str, needs: &str) -> String {
    format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\ntoolchain = \"{}.{}\"\nneeds = {needs}\n", toolchain().0, toolchain().1)
}

/// The files of a program that begins as an example of `package`, and what to say of it.
fn example_of(name: &str, package: &str, wanted: Option<&str>) -> Result<(Files, String), String> {
    let path = PathBuf::from(package);
    let told = |r: crate::settings::Refused| format!("{}: {}", r.path, r.diags[0].message);
    let folder = path.join(EXAMPLES);
    let found = Project::around(&path.join(FILE)).map_err(told)?;
    let web = &found.packages[0];
    if web.name.is_empty() || !web.folder.join(file_of(&web.name)).is_file() {
        return Err(format!("`{package}` is no folder of a package that others can import"));
    }
    let mut examples = Vec::new();
    if folder.is_dir() {
        files(&folder, &mut examples).map_err(|e| format!("{}: {e}", folder.display()))?;
    }
    let called = |p: &PathBuf| p.file_stem().unwrap_or_default().to_string_lossy().into_owned();
    let starts = |p: &PathBuf| std::fs::read_to_string(p).is_ok_and(|t| t.contains("fn main("));
    examples.retain(starts);
    examples.sort();
    let names: Vec<String> = examples.iter().map(called).collect();
    let chosen: Vec<&PathBuf> = examples.iter().filter(|p| wanted.is_none_or(|w| called(p) == w)).collect();
    let [chosen] = chosen[..] else {
        return Err(match names.len() {
            0 => format!("`{package}` has no `{EXAMPLES}/` with a `fn main`"),
            _ => format!("say which of its examples with `--example`: {}", names.join(", ")),
        });
    };
    let text = std::fs::read_to_string(chosen).map_err(|e| format!("{}: {e}", chosen.display()))?;
    let project = Project::around(chosen).map_err(told)?;
    let source = Source::load(&chosen.display().to_string(), &HashMap::from([(String::new(), text)]), Arc::new(project));
    if let Some(d) = source.slips.first().or(source.refused.first()) {
        return Err(format!("{}:{}: {}", source.path(d.at), d.at.line, d.message));
    }
    let mut files: Files = Vec::new();
    let mut needs: Vec<String> = Vec::new();
    for part in source.parts.iter().filter(|p| p.package == 0) {
        files.push((file_of(if part.module.is_empty() { MAIN } else { &part.module }), source.text[part.start..part.end].into()));
        let fns = part.file.items.iter().flat_map(|i| match &i.kind {
            ItemKind::Fn(f) | ItemKind::ExternC(_, f) => vec![f],
            ItemKind::Impl { fns, .. } => fns.iter().collect::<Vec<&FnDef>>(),
            ItemKind::Type(_) | ItemKind::Const(..) | ItemKind::Interface(..) | ItemKind::Test(..) => vec![],
        });
        needs.extend(fns.flat_map(|f| &f.head.needs).map(|e| e.path.text()).filter(|n| has(n).is_some()));
    }
    needs.sort();
    needs.dedup();
    let quoted = |all: &[String]| format!("[{}]", all.iter().map(|n| format!("\"{n}\"")).collect::<Vec<_>>().join(", "));
    let mut settings = about(name, &quoted(&needs)) + "\n[deps]\n";
    for (dep, i) in source.project.packages[0].uses.iter().filter(|u| source.parts.iter().any(|p| p.package == u.1 && source.parts.iter().any(|from| from.package == 0 && from.names.values().any(|m| *m == p.module)))) {
        settings += &row(dep, &source.project, *i)?;
    }
    files.insert(0, (FILE.into(), settings));
    Ok((files, format!(" that begins as `{}`. It allows {} to itself, and to its dependencies what `{FILE}` says", chosen.display(), if needs.is_empty() { "nothing".into() } else { needs.join(", ") })))
}

/// The row of `[deps]` for a package that lies on this machine, seen from a folder beside us.
fn row(name: &str, project: &Project, package: usize) -> Result<String, String> {
    let needs: Vec<String> = project.asks(package).iter().map(|n| format!("\"{n}\"")).collect();
    let package = &project.packages[package];
    let folder = if package.folder.is_absolute() { package.folder.clone() } else { joined(Path::new(".."), &package.folder.to_string_lossy()) };
    let path = folder.to_str().filter(|p| !p.contains(['"', '\\', '\n'])).ok_or(format!("a setting cannot hold the path of `{name}`"))?;
    Ok(format!("{name} = {{ path = \"{path}\", version = \"{}\", needs = [{}] }}\n", package.version.expect("a package has one"), needs.join(", ")))
}
