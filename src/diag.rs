//! What the tool says when a program is wrong.

use crate::ast::Span;

#[derive(Debug, Clone)]
pub struct Diag {
    pub code: &'static str,
    pub at: Span,
    pub message: String,
    /// The definition it is in. Empty for a syntax error.
    pub def: String,
    /// Other places that explain it.
    pub because: Vec<(Span, String)>,
    pub fix: Option<String>,
}

impl Diag {
    pub fn new(code: &'static str, at: Span, message: String) -> Diag {
        Diag { code, at, message, def: String::new(), because: Vec::new(), fix: None }
    }
}
