//! Report proof failures on the same Cargo stream as rustc diagnostics.
use crate::{
    session::Session,
    verify::{self, Source},
};
use alaya::language::Book;
use serde_json::{Value, json};
use std::fs;

fn position(s: &str) -> Option<(usize, usize)> {
    let mut parts = s.splitn(3, ':');
    let line = parts.next()?.parse().ok()?;
    let column = parts.next()?.parse().ok()?;
    parts.next()?;
    (line > 0 && column > 0).then_some((line, column))
}

impl Source {
    // The verifier names nested requests as .../preN/holeM or .../holeM.
    // Retain its enclosing location when we cannot identify that binding.
    pub fn proof_diagnostic(&self, book: &Book, error: &str) -> String {
        let pinpoint = || {
            let at = position(error)?;
            let detail = error.splitn(3, ':').nth(2)?;
            let (name, _) = detail.split_once(": ")?;
            let (owner, index) = name.rsplit_once("/hole")?;
            let premise = match owner.rsplit('/').next()?.strip_prefix("pre") {
                Some(n) => n.parse().ok()?,
                None => 0,
            };
            let (line, col) = book.hole_site(at, premise, index.parse().ok()?)?;
            Some(format!("{}:{line}:{col}:{detail}", self.file))
        };
        pinpoint().unwrap_or_else(|| self.diagnostic(error))
    }

    pub fn diagnostic(&self, error: &str) -> String {
        if position(error).is_some() {
            format!("{}:{error}", self.file)
        } else {
            format!("{} ({})\n{error}", self.file, self.item)
        }
    }

    fn span(&self, session: &Session, error: &str) -> Option<Value> {
        let site = error.strip_prefix(&self.file)?.strip_prefix(':')?;
        let (line, column) = position(site)?;
        let path = session.root.join(&self.file).canonicalize().ok()?;
        path.strip_prefix(&session.root).ok()?;
        let source = fs::read_to_string(&path).ok()?;
        let mut lines = source.split_inclusive('\n');
        let offset: usize = lines.by_ref().take(line - 1).map(str::len).sum();
        let text = lines.next()?.trim_end_matches(['\n', '\r']);
        // Expanded tokens can have synthetic positions. Only highlight a
        // source line if it is the one that the proof reader actually saw.
        if text != self.text.lines().nth(line - 1)? {
            return None;
        }
        let (start, ch) = text.char_indices().nth(column - 1)?;
        let width = text[start..]
            .chars()
            .take_while(|c| c.is_alphanumeric() || *c == '_')
            .map(char::len_utf8)
            .sum::<usize>()
            .max(ch.len_utf8());
        let end = column + text[start..start + width].chars().count();
        Some(json!({
            "file_name":path, "byte_start":offset+start, "byte_end":offset+start+width,
            "line_start":line, "line_end":line, "column_start":column, "column_end":end,
            "is_primary":true, "label":null, "suggested_replacement":null,
            "suggestion_applicability":null, "expansion":null,
            "text":[{"text":text, "highlight_start":column, "highlight_end":end}]
        }))
    }
}

impl Session {
    pub fn diagnostic(&self, report: &Value, message: &str) {
        if !self.json {
            return;
        }
        let span = verify::sources(self, report)
            .unwrap_or_default()
            .iter()
            .find_map(|src| src.span(self, message));
        let spans = span.into_iter().collect::<Vec<_>>();
        let event = json!({
            "reason":"compiler-message", "package_id":report["package_id"],
            "manifest_path":report["manifest_path"], "target":report["target"],
            "message":{"$message_type":"diagnostic", "message":message, "level":"error",
                "code":null, "spans":spans, "children":[], "rendered":format!("error: {message}\n")}
        });
        println!("{event}");
    }
}
