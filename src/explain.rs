//! What each code means, with a program that is refused for it and one that is not. The programs are tests.

use crate::defs;
use crate::parse::parse;
use crate::types::{LIBRARY, written};

pub struct Entry {
    pub code: &'static str,
    pub rule: &'static str,
    pub refused: Files,
    pub accepted: Files,
}

/// The name and the text of each file of a program, the one that `wave` is given first.
pub type Files = &'static [(&'static str, &'static str)];

/// Above each further file stands its name.
pub fn shown(files: Files) -> String {
    let more = files[1..].iter().map(|(name, text)| format!("\n`{name}{}`:\n\n{text}", if name.ends_with(".toml") { "" } else { ".wave" }));
    crate::unseen::harmless(&[files[0].1.to_string()].into_iter().chain(more).collect::<String>())
}

/// The types and functions of a module of the library, as it declares them, with what stands above each. One written in Wave
/// may have some in `std.wave` too.
pub fn module(name: &str) -> Option<String> {
    [in_wave(name), declared(name)].into_iter().flatten().reduce(|a, b| a + &b)
}

fn in_wave(name: &str) -> Option<String> {
    let text = written(name)?;
    let (file, _) = parse(text).expect("the library parses");
    let defs = defs::all(name, &file);
    let above = |at: usize| text[..at].rfind("\n\n").map_or(0, |i| i + 2);
    let shown = file.items.iter().filter(|i| i.public).filter_map(|i| defs.iter().find(|d| d.at.start == i.at.start)).map(|d| format!("\n{}{}\n", &text[above(d.at.start)..d.at.start], d.head(text)));
    Some(text.split_once("\n\n").map(|t| format!("{}\n", t.0)).into_iter().chain(shown).collect())
}

fn declared(name: &str) -> Option<String> {
    let of = |line: &str| line.strip_prefix("type ").and_then(|l| l.strip_prefix(name)).is_some_and(|l| l.starts_with(['.', '_']));
    let types: String = LIBRARY.lines().filter(|l| of(l)).map(|l| format!("{l}\n")).collect();
    let (_, rest) = LIBRARY.split_once(&format!("\ninterface {name} {{\n"))?;
    Some(format!("{types}\n{}\n", rest.split_once("\n}")?.0))
}

macro_rules! files {
    ($only:literal) => {
        &[($only, include_str!(concat!("../tests/", $only, ".wave")))]
    };
    ($only:literal toml) => {
        &[($only, include_str!(concat!("../tests/", $only, ".toml")))]
    };
    ($folder:literal tomls $($file:literal)+) => {
        &[$((concat!($file, "/wave.toml"), include_str!(concat!("../tests/", $folder, "/", $file, "/wave.toml")))),+]
    };
    ($folder:literal toml $($file:literal)+) => {
        &[("wave.toml", include_str!(concat!("../tests/", $folder, "/wave.toml"))), $(($file, include_str!(concat!("../tests/", $folder, "/", $file, ".wave")))),+]
    };
    ($folder:literal $($file:literal)+) => {
        &[$(($file, include_str!(concat!("../tests/", $folder, "/", $file, ".wave")))),+]
    };
}

/// Code, a file under `tests/` that shows it, one that is fine, and the rule. Most show a program; one of several files is
/// its folder and their names.
macro_rules! entries {
    ($($code:literal, $($refused:literal)+ $($what:ident $($more:literal)*)?, $($accepted:literal)+ $($other:ident $($rest:literal)*)?, $rule:literal;)*) => {
        &[$(Entry {
            code: $code,
            rule: $rule,
            refused: files!($($refused)+ $($what $($more)*)?),
            accepted: files!($($accepted)+ $($other $($rest)*)?),
        }),*]
    };
}

pub const ENTRIES: &[Entry] = entries! {
    "E0001", "reject/scope_module", "explain/E0001",
        "A feature of a later version is refused by name, and never half works. The roadmap in SPEC.md says which version has it. Tasks, channels and the clock are checked in full first, so a program refused only for these is right in every other way.";
    "E0002", "reject/syntax_chained_comparison", "explain/E0002",
        "The text does not follow the grammar. Reading stops at the first mistake, so there may be more after it. Names have only the letters `a` to `z`, digits and `_`, nothing nests more than 1,000 levels deep, and a character that nobody sees, such as one that turns the direction of text, is written `\\u{202E}`.";
    "E0101", "reject/name_not_imported", "explain/E0101",
        "Every name is a parameter, a variable, something this file defines, or something from the library or another file. A module is imported before it is used, and names are written in small letters.";
    "E0102", "reject/type_builtin_name", "explain/E0102",
        "A name is defined once in a file, and a built-in type keeps its name.";
    "E0103", "reject/type_arity", "explain/E0103",
        "A type or function takes exactly as many type arguments as it declares, and a number where it declares `[n: int]`.";
    "E0104", "reject/type_endless", "explain/E0104",
        "A type cannot hold itself directly, because it would have no size. Put a `box`, a `vec` or an id in between. Nor may a value take more than 16 MiB, or a type be made of more than 256 others.";
    "E0105", "reject/call_method", "explain/E0105",
        "A call names a function and gives one argument for each parameter. There are no methods: the value is the first argument. A variant with values is always written with them.";
    "E0106", "reject/literal_range", "explain/E0106",
        "A number must fit the type that is wanted where it stands. Without one it is an `i64`. One with a fraction may lose digits, but does not become infinity or zero.";
    "E0107", "reject/variant_of_union", "explain/E0107",
        "A name that could mean two things is an error. The type that is wanted decides between variants of the same name, and where it is a union that has several, the enum stands in front: `net_err.denied`.";
    "E0108", "reject/impl_differs", "explain/E0108",
        "An `impl` has exactly the functions of its interface, with the same parameters, result and failures. `main` takes nothing or one `vec[string]`, gives nothing or a whole number, and cannot fail.";
    "E0109", "reject/pattern_catches_all", "explain/E0109",
        "A bare name in a pattern is a variant of the matched type, or a new name that matches everything. A name that is a variant or constant of something else is refused, and alternatives bind the same names.";
    "E0110", "reject/type_mismatch", "explain/E0110",
        "A value has the type that is wanted where it stands. Nothing is converted silently except a `string` read as `str`, a `vec` or `array` read as `slice`, and a `box` read as what is in it.";
    "E0111", "reject/match_incomplete_number", "explain/E0111",
        "A `match` covers every case. The message names one that is missing.";
    "E0112", "reject/match_useless", "explain/E0112",
        "Every arm of a `match` can be reached: what the arms above it cover is not written again.";
    "E0113", "reject/bound_missing", "explain/E0113",
        "An operator or a generic function asks something of a type, such as `eq`, `order` or `show`. A type of your own `derives` it or has an `impl`, and a type parameter names it as a bound.";
    "E0114", "reject/with_needs_else", "explain/E0114",
        "A thing is used in a way it does not have. What may be absent is opened by `with … else`, a map is read with `lookup`, and only a vector, a range or something like them can be looped over. A deferred statement runs while its block is left, so nothing in it leaves that block again.";
    "E0115", "reject/unused_result", "explain/E0115",
        "A value that nobody uses is a mistake, and so is a failure that an empty `catch e { }` swallows. A `bool`, an `option`, a `result` or what C gives back may say that something failed, so look at it. Write `_ = …` or `catch _ { }` to ignore one on purpose.";
    "E0116", "reject/array_empty", "explain/E0116",
        "A type that nothing decides is written down.";
    "E0117", "reject/field_unnamed", "explain/E0117",
        "A struct is built with every field named, in order, and only the fields it has can be read. What is in a `fs.file` is private to `fs`, and of a `net.conn` only the two halves can be named.";
    "E0118", "reject/shadow", "explain/E0118",
        "A name means one thing. A second variable with the same name is refused while the first can be seen.";
    "E0119", "reject/failure_unmarked", "explain/E0119",
        "A call that can fail is marked: `try` passes the failure on, and `catch` handles it.";
    "E0120", "reject/try_nothing", "explain/E0120",
        "`try` and `catch` go in front of one call that can fail, and nowhere else. `else` stands behind what gives an `option`, or one call that can fail.";
    "E0121", "reject/break_outside", "explain/E0121",
        "`break` and `continue` stand inside a loop of the same function.";
    "E0122", "reject/failure_undeclared", "explain/E0122",
        "A function lists every failure it passes on after `fails`. A deferred statement may not fail at all.";
    "E0123", "reject/unreachable", "explain/E0123",
        "No statement follows one that always leaves.";
    "E0124", "reject/yield_plain", "explain/E0124",
        "`yield` lends to the caller's block, so only an `access fn` or an `iter fn` has it, outside its closures, deferred statements and the body of a `par for`.";
    "E0125", "reject/dyn_gives_self", "explain/E0125",
        "A `dyn` hides which type is inside. So each method of its interface takes `self` first, names it nowhere else, and has no type parameters. `eq`, `hash`, `order` and `show` have no method to call, so there is no `dyn` of them.";
    "E0126", "reject/types_ever_larger", "explain/E0126",
        "A type or function with type parameters does not come back to itself with a type argument that has grown. Each step would need code of its own, for ever larger types without end. All calls together need at most 10,000 copies of generic functions.";
    "E0127", "reject/private_field_read" "private_field_read" "units", "explain/E0127" "E0127" "units",
        "Only what is `pub` can be used from another file: types, functions, constants, interfaces, and each field by itself. Whoever builds a struct or takes it apart needs all of its fields. Write `pub` in front of it there, or call a function that does it.";
    "E0128", "reject/impl_of_neither" "impl_of_neither" "shapes" "units", "explain/E0128" "E0128" "shapes",
        "An interface is implemented once for a type, in the file of the type or of the interface. Anywhere else, another file could do it too.";
    "E0129", "packages/cases/shows_hidden" toml "say" "inner", "explain/E0129" toml "say" "words",
        "What a public signature of a package names comes from a module that others can import too: the front, or one that `public` lists. Otherwise they get values of a type that they cannot name.";
    "E0190", "reject/hole", "explain/E0190",
        "A `?` stands for code that is not written yet. The message says what type goes there and which names fit.";
    "E0201", "reject/view_in_field", "explain/E0201",
        "A reference such as `str`, `slice` or a closure is passed down or named, and never stored, returned by a function type or moved into a closure. Store an owned value, an id or a span. A constant alone may keep texts, such as an `array[str, 4]`: every one is a literal, and nothing changes the table.";
    "E0202", "reject/copy_of_owned", "explain/E0202",
        "A `copy struct` holds only what is copied by copying its bytes: numbers, ids, handles and other `copy` types.";
    "E0203", "reject/linear_in_generic", "explain/E0203",
        "A value that must be used up cannot go where it might be dropped: into a `dyn`, or into a type parameter without the bound `any`.";
    "E0204", "reject/copy_linear", "explain/E0204",
        "A value that must be used up exists once, so neither `copy` nor `old` can make a second one.";
    "E0205", "reject/change_let", "explain/E0205",
        "Only a `var`, a `mut` parameter and a `mut` name in a `with`, `for` or `match mut` can be changed.";
    "E0206", "reject/capture_unlisted", "explain/E0206",
        "A closure reads the variables around it freely, and lists what it changes or takes: `fn[mut n, move s](…)`.";
    "E0207", "reject/move_one_path", "explain/E0207",
        "Where two paths meet, a variable is moved on both or on neither. An arm of an `if`, a `match` or a `with` drops what only another arm moved, unless it is linear or something still refers to it.";
    "E0208", "reject/move_in_loop", "explain/E0208",
        "A loop leaves every variable from outside as it found it, since the next round needs it too.";
    "E0209", "reject/view_reassigned", "explain/E0209",
        "A reference points at one thing for as long as it has a name. Another thing gets another name.";
    "E0210", "reject/mut_missing", "explain/E0210",
        "What a call may change is marked at the call, and what a function lends to be changed is marked where it is lent: both say `mut`.";
    "E0211", "reject/move_to_reader", "explain/E0211",
        "`mut` and `move` stand only where the parameter has the same mode.";
    "E0212", "reject/copy_silent", "explain/E0212",
        "A value that owns memory changes hands only by `move`, and is doubled only by `copy`. What is merely lent can be copied and not moved.";
    "E0213", "reject/move_borrowed", "explain/E0213",
        "Only a whole variable that owns its value can be moved. A parameter owns its value when it is declared `move`. What a call makes belongs to nobody yet, so it is taken without the word.";
    "E0214", "reject/move_used", "explain/E0214",
        "A variable that was moved away is gone, until all of it is assigned again.";
    "E0301", "reject/from_missing", "explain/E0301",
        "A function that returns a reference says `from` which parameter it comes from. Callers then know what stays held.";
    "E0302", "reject/from_moved", "explain/E0302",
        "Nothing can refer into a parameter that was moved in, because it dies with the call.";
    "E0303", "reject/root_temporary", "explain/E0303",
        "A value without a name ends with its statement, so no reference into it may outlive that. Name the value first.";
    "E0304", "reject/root_returned_local", "explain/E0304",
        "A reference may not leave the block that declares what it refers into.";
    "E0305", "reject/from_path_private", "explain/E0305",
        "What `from` names in a public function is a promise to its callers, so each field on the way to it is one that they can see.";
    "E0306", "reject/root_not_named", "explain/E0306",
        "A returned reference points only into the parameters that `from` names, and where it names a path of fields, only into the place that this leads to. Under `from const` it gives only what lasts as long as the program.";
    "E0307", "reject/access_leaves_block", "explain/E0307",
        "What an `access fn` lends ends with the block that opened it, because the rest of the function runs then. The same holds for what an `iter fn` with a `mut` parameter gives to a loop.";
    "E0308", "reject/access_let", "explain/E0308",
        "An `access fn` is opened only by `with`, and an `iter fn` only by `for`. If a `catch` takes its failure, that must leave.";
    "E0312", "reject/hold_let", "explain/E0312",
        "While something is lent, its owner is held: a reader keeps it from being changed or moved, and a `mut` keeps it from being touched. A call holds until it returns, a `with`, `for` or `match` until it ends, and a `let` until the end of its block.";
    "E0401", "reject/fails_linear", "explain/E0401",
        "A failure may be dropped by whoever catches it, so it cannot be a value that must be used up.";
    "E0402", "reject/linear_early_return", "explain/E0402",
        "A value of a `linear` type is used up exactly once on every way out: a `return`, a failure, and a cancellation at an `await`. `defer` the call that ends it, or `errdefer` it until it is handed on.";
    "E0403", "reject/linear_overwritten", "explain/E0403",
        "Assigning to a variable would drop what is in it, so a value that must be used up is used up first.";
    "E0405", "reject/linear_in_flight", "explain/E0405",
        "Once an argument that must be used up is on its way into a call, no later argument may fail, pause or leave. Do that step first.";
    "E0406", "reject/linear_undeclared", "explain/E0406",
        "A type that holds something that must be used up is itself declared `linear`, so that everyone who has one can see it.";
    "E0407", "reject/access_never", "explain/E0407",
        "An `access fn` yields exactly once on every path, or leaves with `return none` before that when its result is a `t?`.";
    "E0408", "reject/access_fails_late", "explain/E0408",
        "What runs after the caller's block may neither fail nor pause: everything after the `yield` of an `access fn`, and the deferred statements of an `iter fn`.";
    "E0409", "reject/iter_takes_linear", "explain/E0409",
        "A loop may leave an `iter fn` at any `yield`, so it can neither take nor give out what must be used up. `drain` does that.";
    "E0501", "reject/effect_unknown", "explain/E0501",
        "The effects are a fixed list: `alloc`, `suspend`, `par`, `lock`, `ffi` and the ones under `io`. `needs` may also name a parameter that is a function, or a method such as `s.get`; `await` in front lets it pause. A function type says `needs` as well, unless it is that of a parameter of a named function, which a clause can speak of.";
    "E0502", "reject/effect_undeclared", "explain/E0502",
        "A function declares every effect of its body in `needs`. Adding one to a public function is for the owner of the program to decide.";
    "E0503", "reject/effect_not_allowed", "explain/E0503",
        "A function passed as an argument may do what the parameter's type allows, and may pause only where `needs` says `await f`. A call that pauses takes its frame from the heap when tasks may call the function at the same time, or when it comes as a `fnptr` from a variable; its type then says `alloc`. An `impl` may do less than its interface says, and never more.";
    "E0550", "packages/cases/ceiling_own" toml "main" "load", "explain/E0550" toml "main",
        "No function of a package needs more than `needs` in its `wave.toml` allows, and only the owner raises that. A dependency has two ceilings, its own and what `[deps]` of whoever uses it allows, and the smaller one holds, also for all that it brings along. A package that answers for its C does not say `ffi`, and instead the program says that it trusts it, with `trust = [\"brotli\"]` under `[package]`.";
    "E0601", "reject/clause_empty", "explain/E0601",
        "A clause says something about the function: `requires` about a parameter, `ensures` about the result or a `mut` parameter. Comparing a thing with itself says nothing, and neither does a part that is true for every value of its types, such as `len(x) >= 0`.";
    "E0602", "reject/clause_loops", "explain/E0602",
        "A plain clause runs on every call, so it takes the same short time for every input. Mark a slower one `audit`, and it runs in `check` and tests only.";
    "E0603", "reject/example_with_effects", "explain/E0603",
        "An example gives the same answer on every run, so its function needs at most `alloc`. Anything else is tried in a `test`.";
    "E0604", "reject/changes_unknown", "explain/E0604",
        "`changes` lists parts of `mut` parameters.";
    "E0605", "reject/changes_unlisted", "explain/E0605",
        "With a `changes` clause, the body changes nothing else in its `mut` parameters.";
    "E0606", "reject/lend_guarded_field", "explain/E0606",
        "A plain function cannot lend a field that an invariant mentions, since nobody would check the invariant afterwards. An `access fn` can.";
    "E0607", "reject/quant_plain", "explain/E0607",
        "`all` and `any` walk a range, so they stand in `audit` clauses only.";
    "E0608", "reject/invariant_open", "explain/E0608",
        "An `invariant` speaks only of private fields. Everyone who has the value can change a `pub` one, and only the functions of its own file are checked.";
    "E0610", "reject/example_false", "explain/E0610",
        "Every `example` is run, and must be true.";
    "E0611", "reject/example_traps", "explain/E0611",
        "Every `example` finishes: it neither traps nor runs without an end.";
    "E0612", "reject/traps_returns", "explain/E0612",
        "What `traps` names is run, and must stop the program.";
    "E0613", "reject/test_fails", "explain/E0613",
        "Every `test` finishes with all its assertions true.";
    "E0614", "reject/allowed_input_traps", "explain/E0614",
        "What `requires` allows must work. `check` makes up inputs, and shows the smallest one it found that traps or breaks a clause.";
    "E0615", "reject/const_traps", "explain/E0615",
        "Every constant is computed by `check`, whether it is used or not. It has to finish, without a trap or a broken contract.";
    "E0616", "reject/pretend_outside_test", "explain/E0616",
        "`pretend` says what a `test` finds outside of the program, such as a variable of the environment. Only the block of a `test` calls it, so no program can fool itself when it runs.";
    "E0701", "reject/await_missing", "explain/E0701",
        "What can pause says so with `await`. That covers file io, a call to a function that was passed in, where `needs` says `await f`, and a nursery, which waits for its tasks when its block ends.";
    "E0702", "reject/await_nothing", "explain/E0702",
        "`await` goes in front of one call that can pause, or of a nursery, after `try`: `try await f()`. `spawn` waits only in a nursery of a fixed size, such as `nursery[4] n`.";
    "E0703", "reject/await_recursive", "explain/E0703",
        "The frame of a call that can pause lies inside its caller's, so its size must be known. Recursion, a `fnptr` and a `dyn` have no fixed size, and are written `await box f()`, which needs `alloc`. What a `for` or `with` opens lies there too while the block waits.";
    "E0704", "reject/task_captures_inside", "explain/E0704",
        "A task may run until its nursery ends, which is after the end of the block. So it refers only to variables from outside the nursery, and takes everything else along: `fn[move x]() { … }`.";
    "E0705", "reject/nursery_as_value", "explain/E0705",
        "A task starts by `spawn(n, fn[…]() { … })` in the block of `nursery n`. The name is no value: no function, closure or deferred statement gets it, so no task can start after the end.";
    "E0706", "reject/nursery_gives_linear", "explain/E0706",
        "A nursery may still fail after its block has its value, and that value is dropped then. So what must be used up stays inside, or in a variable from outside.";
    "E0707", "reject/signal_const", "explain/E0707",
        "A `channel.sender`, a `channel.receiver`, a `signal` and an `atomic` change while they are only lent. So none is in a constant, where everyone would share it, and no clause hands one to a function, since a clause may be left out.";
    "E0708", "reject/task_changes_in_loop", "explain/E0708",
        "The tasks of all rounds run at the same time, so none of them may change a variable from outside the loop. They send what they find through a channel, or one task does the whole loop.";
    "E0709", "reject/atomic_spin", "explain/E0709",
        "A `while` that only looks at an atomic until somebody changes it keeps its thread, and may hang for ever. So does one that tries the same `cas` or `swap` again and again. Wait with a `signal` or a channel.";
    "E0710", "reject/par_sum", "explain/E0710",
        "The items of a `par for` run on several cores at once. So its body reads what is outside, and changes only its own item. Give each item a place of its own and put them together after the loop, or count in an `atomic`.";
    "E0711", "reject/par_words", "explain/E0711",
        "A `par for` goes over what lies there all at once: a range, a list, a map or the pieces of `chunks`. What is found one after the other, such as `words`, is collected into a list first.";
    "E0712", "reject/par_waits", "explain/E0712",
        "The body of a `par for` may need `alloc`, `par`, `io.term` and `io.clock`. It neither waits nor calls C, and what a caller passes in says what it needs. C that a package answers for may be called there if the package says `threads = true`.";
    "E0713", "reject/par_break", "explain/E0713",
        "`break` and `return` cannot leave a `par for`, since other items run at the same time. `continue` ends the item, and `fail` ends the loop.";
    "E0714", "reject/isolate_changes", "explain/E0714",
        "An isolate may end anywhere, and its memory goes with it. So it only reads what it is lent, and gives back a copy. Only work that waits takes something along by `move`: a `net.conn`, an `fs.file`, an `fs.appended` or a `proc.child`, which a trap closes. Nothing crosses its border that others can change, that is counted or that may hide such a thing: no `mut`, channel, signal, atomic, hook, `blob`, `dyn`, pointer of C or closure, and a value of a type parameter only with the bound `isolate.value`. What has to stay with the caller, work that waits asks for by a function: `isolate.outside(f)` among what it takes. That lends its question, and its answer is copied.";
    "E0715", "reject/isolate_closure", "explain/E0715",
        "The work of an isolate is the name of a function or a `fnptr`, which has nothing with it. It needs at most `alloc`, `io.term` and `io.clock`. What it does besides, a trap could not undo. Work that waits may need `io` and `par` as well, since what it opens is closed at a trap, but it starts no task and shares out no loop. No work gets to C, also where a package answers for it and no signature shows it.";
    "E0716", "reject/lock_waits", "explain/E0716",
        "A `lock` block neither waits for anything nor makes others wait long. It has no `await`, no `yield`, no `io.term`, no call that needs `lock`, and no call of a function or method whose effects nothing spells out. So one mutex is held at a time, or several that one `lock(a, b)` took in one order, and mutexes cannot deadlock.";
    "E0717", "reject/mutex_of_signal", "explain/E0717",
        "What a `mutex` holds is used by one thread after the other and dropped by whoever has the mutex last. So it is a value of its own: no reference, nothing that must be used up, no `dyn`, and nothing that belongs to the tasks of one thread. A type parameter says that with the bound `mutex.value`.";
    "E0801", "reject/c_struct", "explain/E0801",
        "Between Wave and C pass numbers, an `extern struct` as a pointer to it, a `slice` as a pointer only, a `string` as `cstr`, and `cptr[db]` for a pointer whose target is C's own, where `type db = extern struct {}`. `cptr[c_char]` points to text of C. One that may be null is an `option`, also of `cstr`, a `slice` or an `extern struct`. With `type db = linear extern struct {}` a pointer has to be ended once, by a function that takes it by `move`. A function is a `fnptr`, which takes what C can give and gives back a number.";
    "E0802", "reject/c_no_length", "explain/E0802",
        "C gets a `slice` as a pointer without a length, so a `requires` says how long the slice must be: `len(p)` alone is at least something C is told, or a number above zero. It says so in every case, so not under `or`, `not` or `if`.";
    "E0803", "reject/c_without_ffi", "explain/E0803",
        "An `extern \"c\"` says only what C can keep to: it needs `ffi`, and has no `fails`, `from` or `changes`. Its only type parameter may be the `s` that ties a function to what C hands back to it: `f: fnptr(hook.id[s], …)` and `ctx: hook.id[s]`, or `f: fnptr(mut s, …)` and `ctx: mut s`. What a function in it needs is left out, since whoever passes one needs the same.";
    "E0804", "reject/export_str", "explain/E0804",
        "A `pub extern fn` says only what C can say: numbers, a `slice` of them, an `extern struct`, one `copy enum` to fail with whose variants hold nothing, and a `box` of a type of the program. A struct of another file has only `pub` fields, since C sets them all. What C got in a `box` it lends as `t` or `mut t`, and gives back as `move box[t]`.";
    "E0805", "reject/export_name_free", "explain/E0805",
        "Everything in the header of a library has a name of its own: its functions, its types, the numbers of its errors, and what every library has, which is `trap`, `on_trap`, `tell_crashes`, `ok` and a `_free` for each type that C gets in a `box`.";
    "E0806", "reject/callback_stored", "explain/E0806",
        "An `extern fn` without `pub` is called by C. It takes and gives back what C can say, does not wait or fail, and its name is given to C right in a call, so that C has it for no longer. Its first parameter may be a `mut` context. With an `else` it is a handler of a `hook`, which C keeps: the first parameter is the state, and what stands behind the `else` is known beforehand. A handler takes no mutex, since C may call it on the thread that holds that one.";
    "E0807", "reject/hook_state_reference", "explain/E0807",
        "C calls a handler from any thread, and whoever comes out of a closed hook last frees its state. So a state is a value of its own: no reference, nothing that must be used up, and nothing that belongs to the tasks of one thread. Its handler reaches a task through a `channel.sender`.";
    "E0810", "settings/source_leaves" toml, "explain/E0810" toml,
        "`wave.toml` says of a package its `name`, `version`, `toolchain` and `needs`, and may list what is `public`, what is `withdrawn`, which versions are `unsafe` and why, and whom it trusts with C. `calls` is how deep calls go, from 1 to 1000000. Under `[deps]` stands for each package that it uses where it is, the lowest `version` that will do, and what it `needs` at most. `[c]` has the C library that is called: its `library`, its `headers`, and either its `sources` or `system = true`, and the `frameworks` of macOS that it is linked with there; with `vouches = true` the package answers for that C, and with `threads = true` also on several threads. Those paths stay below the folder of the file, and none of that C runs before `main` or tells the linker what to do. A word without a meaning is an error.";
    "E0811", "headers/number_kind", "explain/E0811",
        "A build compares each `extern \"c\"`, each `extern struct` and each constant of a `c_` type with the headers of C, which are those that `wave.toml` lists and those of C and POSIX. Numbers are alike in kind, size and sign, a read parameter is `const` in C and a `mut` one is not, and a struct has the name, the fields and the layout that it has there. What C gives back is declared even if nobody needs it.";
    "E0812", "headers/name_missing", "explain/E0812",
        "Nothing can be said of a C function or struct that no header in reach has. A struct may be the program's own, if C has nothing but a `void *` wherever it goes. Where a library is not that of C or POSIX, `wave.toml` lists its headers.";
    "E0813", "reject/extern_twice" "extern_twice" "clock_c", "explain/E0813" "E0813" "letters",
        "Files that declare the same function of C declare it word for word alike, and the same type of C is `linear` in all of them or in none. A header is no judge of that: which function ends something, what a call waits for and which lengths it needs, only the declaration says.";
    "E0814", "c/missed" toml "missed", "explain/E0814",
        "A header only says that a function is there. What a program is linked with has to have it: the C library, a file among the `sources` of `wave.toml`, or the `library` of the system that it names. The same holds for what those sources use.";
    "E0901", "packages/cases/circle" tomls "app" "one" "two", "explain/E0901" "E0901" "land" "units",
        "Packages do not use each other in a circle: what both need goes into a third. The files of one package may import each other so. What needs an order still has one: constants that need each other are `E0615`, and types that hold each other have no size, `E0104`.";
    "E0902", "reject/module_same_last_part" "module_same_last_part" "geo/units" "sea/units", "explain/E0902" "E0902" "geo/land" "geo/sea",
        "A file is called by the last part of its import, so two with the same last part cannot be told apart. No file is called like a module of the library, and none is imported twice.";
    "E0903", "reject/module_link_out" "module_link_out", "explain/E0903" "E0903" "geo/sea",
        "`import geo.sea` reads the file `geo/sea.wave`, from the folder of the file that `wave` was given. It is a file of its own under exactly that name, which can be read and lies in that folder, also when links are followed.";
    "E0904", "reject/embed_in_function", "explain/E0904" "E0904",
        "A function of `embed` stands only as the whole value of a `const`, with the path written there as a text. So which files a program holds is known by looking, and nothing that runs reads one. Whoever needs the file uses the constant.";
    "E0905", "reject/embed_missing" "embed_missing", "explain/E0905" "E0905",
        "A constant holds a file of its package, by a path from the folder of the package, or of the file that `wave` was given where there is no `wave.toml`. The path has `/` between its parts, none of them empty, `.` or `..`, in printable ASCII; no link may lead out, and the file is found under exactly that spelling. It is a regular file of at most 16 MiB, and UTF-8 where it is taken as text.";
    "calls_c", "run/test_of_c", "remark/nothing",
        "A test that calls C is run by compiled programs only: by `wave ci`, and by what `wave build --tests` makes. `check` runs no C, and says how many tests it left out. So it is with an `example` that gets to C for which a package answers.";
    "longer", "remark/longer", "remark/nothing",
        "This says in more words what the language has a word for. `check --fix` writes the shorter form.";
    "lost", "remark/lost_event", "explain/lost",
        "A handler that takes its state `mut` is not run while the state is in use, and one without a result has no way to say so. Such an event is lost. A `channel.sender` is only read, so all of them get through until the channel is full.";
    "unsaid", "remark/unsaid_field", "remark/nothing",
        "The `ensures` of a public function speak of a `mut` parameter, and the function changes a part of it that none of its clauses mentions. So what they say of the parameter is less than what happens to it.";
    "untested", "remark/untested_ensures", "remark/nothing",
        "`check` tries each contract on made-up inputs and changed bodies. This clause was never tried, or nothing made it false, so it may say less than it seems to.";
    "unused", "remark/unused_import", "explain/E0101",
        "An import that nothing needs.";
    "unspecified", "options/clamp", "remark/nothing",
        "Only with `--mutate`. No clause or example says what this function does.";
    "survived", "options/clamp", "remark/nothing",
        "Only with `--mutate`. This change to the body went past every clause and example, so none of them says that it matters.";
    "notices", "options/clamp", "remark/nothing",
        "Only with `--mutate`. How many of the small changes to this body its clauses and examples noticed.";
};
