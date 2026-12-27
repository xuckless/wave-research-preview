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

/// The first and the last of each group beyond ASCII that would not be seen as what it is in a line: `text.is_unseen` of
/// the library has the same.
const IN_A_LINE: &[u32] = &[
    0x80, 0xa0, 0xad, 0xad, 0x34f, 0x34f, 0x61c, 0x61c, 0x115f, 0x1160, 0x1680, 0x1680, 0x17b4, 0x17b5, 0x180b, 0x180f,
    0x2000, 0x200f, 0x2028, 0x202f, 0x205f, 0x206f, 0x2800, 0x2800, 0x3000, 0x3000, 0x3164, 0x3164, 0xfeff, 0xfeff,
    0xffa0, 0xffa0, 0xfff0, 0xfffb, 0x1bca0, 0x1bca3, 0x1d173, 0x1d17a, 0xe0000, 0xe0fff,
];

/// A text in quotes, as a part of a value is shown. Nothing in it can end the text or the line, or change a terminal.
pub fn quoted(text: &str) -> String {
    let parts = text.chars().map(|c| match c {
        '\n' => "\\n".into(),
        '\r' => "\\r".into(),
        '\t' => "\\t".into(),
        '"' | '\\' => format!("\\{c}"),
        c if c.is_control() || IN_A_LINE.chunks(2).any(|r| (r[0]..=r[1]).contains(&u32::from(c))) => format!("\\u{{{:02x}}}", u32::from(c)),
        c => c.to_string(),
    });
    format!("\"{}\"", parts.collect::<String>())
}

pub fn number(c: char) -> String {
    format!("\\u{{{:X}}}", u32::from(c))
}

/// Text as it can be printed, with the number of what is not seen or what a terminal obeys. It may come from anybody.
pub fn harmless(text: &str) -> String {
    text.chars().map(|c| if c.is_control() && !['\t', '\n'].contains(&c) || why(c).is_some() { number(c) } else { c.to_string() }).collect()
}
