//! Characters that nobody sees in a file. People review what agents write and read, so neither may find there what the
//! other does not.

const TURN: &str = "changes the order in which the rest of the line is shown";
const HIDE: &str = "can make two texts differ that look the same";
const TELL: &str = "can hide instructions from the person who reviews this";

/// The first and the last of each range, and why they are refused. U+200C, U+200D and U+FE00 to U+FE0F are not here:
/// Persian, the scripts of India and emoji need them.
const RANGES: &[(char, char, &str)] = &[
    ('\u{AD}', '\u{AD}', HIDE), ('\u{61C}', '\u{61C}', TURN), ('\u{180E}', '\u{180E}', HIDE), ('\u{200B}', '\u{200B}', HIDE),
    ('\u{200E}', '\u{200F}', TURN), ('\u{202A}', '\u{202E}', TURN), ('\u{2060}', '\u{2064}', HIDE), ('\u{2066}', '\u{2069}', TURN),
    ('\u{206A}', '\u{206F}', TURN), ('\u{FEFF}', '\u{FEFF}', HIDE), ('\u{FFF9}', '\u{FFFB}', HIDE), ('\u{E0000}', '\u{E007F}', TELL),
    ('\u{E0100}', '\u{E01EF}', TELL),
];

/// Why nobody may write `c` as it is.
pub fn why(c: char) -> Option<&'static str> {
    if c.is_ascii() { None } else { RANGES.iter().find(|r| (r.0..=r.1).contains(&c)).map(|r| r.2) }
}

pub fn number(c: char) -> String {
    format!("\\u{{{:X}}}", u32::from(c))
}

/// Text as it can be printed, with the number of what is not seen or what a terminal obeys. It may come from anybody.
pub fn harmless(text: &str) -> String {
    text.chars().map(|c| if c.is_control() && !['\t', '\n'].contains(&c) || why(c).is_some() { number(c) } else { c.to_string() }).collect()
}
