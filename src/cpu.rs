//! The processors of one architecture that a program can hold code for, and the code that chooses between them.
//!
//! The whole program is compiled once for each. A small `main`, which every processor of the architecture can run, picks one
//! at the start. Clang's own way, `target_clones`, does not link on macOS, and on Linux it keeps a cloned function from being
//! built into another.

pub struct Cpu {
    pub name: &'static str,
    /// What Clang is told. By itself it uses only half of the 512 bits.
    pub flags: &'static [&'static str],
    /// Whether the processor under the program can run this, in C.
    fits: &'static str,
}

/// The best first, since the first that fits is taken. ARM64 has no rows: there every program is built for the baseline.
pub const X86: &[Cpu] = &[
    Cpu { name: "x86-64-v4", flags: &["-march=x86-64-v4", "-mprefer-vector-width=512"], fits: "__builtin_cpu_supports(\"x86-64-v4\")" },
    Cpu { name: "x86-64-v3", flags: &["-march=x86-64-v3"], fits: "__builtin_cpu_supports(\"x86-64-v3\")" },
    Cpu { name: "x86-64", flags: &["-march=x86-64"], fits: "1" },
];

/// Apple's Clang and SDK hold both architectures, so any Mac can build for x86-64.
pub const ARCH: &[&str] = if cfg!(target_os = "macos") { &["-arch", "x86_64"] } else { &[] };
const BUILDS_X86: bool = cfg!(any(target_arch = "x86_64", target_os = "macos"));

/// What a program is built for when nobody says, and what `facts` measures. None is the baseline of this machine.
pub fn usual() -> Vec<&'static Cpu> {
    X86.iter().filter(|c| cfg!(target_arch = "x86_64") && c.name == "x86-64-v3").collect()
}

/// The rows that a list such as `x86-64-v3,x86-64-v4` names.
pub fn named(list: &str) -> Result<Vec<&'static Cpu>, String> {
    if let Some(name) = list.split(',').find(|n| !X86.iter().any(|c| c.name == *n)) {
        let known: Vec<_> = X86.iter().map(|c| c.name).collect();
        return Err(format!("`{name}` is not a processor to build for. There are {}", known.join(", ")));
    }
    if !BUILDS_X86 {
        return Err("this machine cannot build for x86-64".into());
    }
    Ok(X86.iter().filter(|c| list.split(',').any(|n| n == c.name)).collect())
}

/// What `main` is called in the code for `cpu`.
pub fn entry(cpu: &Cpu) -> String {
    format!("wave_{}", cpu.name.replace('-', "_"))
}

/// The `main` that chooses, as C.
pub fn chooser(path: &str, cpus: &[&Cpu]) -> String {
    let rows: String = cpus.iter().map(|c| format!("  extern int {0}(int, char **);\n  if ({1}) return {0}(count, args);\n", entry(c), c.fits)).collect();
    let oldest = cpus.last().map_or("", |c| c.name);
    let why = format!("{path}: this program was built for {oldest}, and this processor lacks some of its instructions");
    format!("#include <stdio.h>\nint main(int count, char **args) {{\n{rows}  fputs({}, stderr);\n  return 2;\n}}\n", crate::emit::quoted(&(why + "\n")))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;
    use std::process::{Command, Stdio};

    /// What a program is built for, what the processor under it has, and which code runs or what is said.
    const CHOICES: &[(&str, &str, &str)] = &[
        ("x86-64-v3", "x86-64 x86-64-v3 x86-64-v4", "wave_x86_64_v3"),
        ("x86-64-v3", "x86-64", "old.wave: this program was built for x86-64-v3, and this processor lacks some of its instructions"),
        ("x86-64-v3,x86-64-v4", "x86-64 x86-64-v3 x86-64-v4", "wave_x86_64_v4"),
        ("x86-64-v3,x86-64-v4", "x86-64 x86-64-v3", "wave_x86_64_v3"),
        ("x86-64-v3,x86-64-v4", "x86-64", "old.wave: this program was built for x86-64-v3, and this processor lacks some of its instructions"),
        ("x86-64,x86-64-v4", "x86-64 x86-64-v3", "wave_x86_64"),
        ("x86-64", "x86-64", "wave_x86_64"),
    ];

    /// The question to the processor is answered by the test, so this runs on every machine.
    #[test]
    fn the_best_that_fits_is_chosen() {
        let out = std::env::current_exe().unwrap().with_extension("chooser");
        for (list, has, want) in CHOICES {
            let cpus: Vec<&Cpu> = X86.iter().filter(|c| list.split(',').any(|n| n == c.name)).collect();
            let entries: String = X86.iter().map(|c| format!("int {0}(int count, char **args) {{ return puts(\"{0}\"), 0; }}\n", entry(c))).collect();
            let c = format!("#include <stdio.h>\n#include <string.h>\n#define __builtin_cpu_supports(n) (strstr(\"{has} \", n \" \") != 0)\n{entries}{}", chooser("old.wave", &cpus));
            let mut clang = Command::new("clang").args(["-x", "c", "-", "-o"]).arg(&out).stdin(Stdio::piped()).spawn().unwrap();
            clang.stdin.take().unwrap().write_all(c.as_bytes()).unwrap();
            assert!(clang.wait().unwrap().success(), "{c}");
            let ran = Command::new(&out).output().unwrap();
            let said = String::from_utf8([ran.stdout, ran.stderr].concat()).unwrap();
            let code = if want.starts_with("wave_") { 0 } else { 2 };
            assert_eq!((said.trim_end(), ran.status.code()), (*want, Some(code)), "{list} on {has}");
        }
    }
}
