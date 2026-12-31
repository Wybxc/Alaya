//! Report proof failures on the same Cargo stream as rustc diagnostics.
use crate::TargetReport;
use crate::{
    archive::Origin,
    session::Session,
    verify::{self, Source},
};
use alaya::language::Book;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::PathBuf,
};
use svr_ir::extraction::FunctionSite;

/// An imported book is checked in the client's kernel. Keep its actual
/// compiler origin only for this invocation, outside the portable archive.
pub(crate) struct ProofLocation<'a> {
    pub report: &'a TargetReport,
    pub src: Source,
    pub book: Book,
    pub imports: BTreeMap<String, Origin>,
}

pub(crate) type ProofLocations<'a> = BTreeMap<PathBuf, ProofLocation<'a>>;

pub(crate) fn imported(error: &str) -> Option<(&str, &str)> {
    error.strip_prefix("in imported proof ")?.split_once('\n')
}

impl<'a> ProofLocation<'a> {
    pub fn error(&self, error: &str) -> (&'a TargetReport, String) {
        (self.report, self.src.proof_diagnostic(&self.book, error))
    }

    // Only follow the imports of this particular client. A logical name
    // need not be unique across unrelated packages or program libraries.
    // A snapshot cannot supply a workspace path or a source span.
    pub fn dependency(
        locations: &ProofLocations<'a>,
        imports: &BTreeMap<String, Origin>,
        error: &str,
    ) -> Option<(&'a TargetReport, String)> {
        let (module, detail) = imported(error)?;
        let mut pending = vec![imports];
        let mut seen = BTreeSet::new();
        while let Some(edges) = pending.pop() {
            for origin in edges.values() {
                let Origin::Workspace(path) = origin else {
                    continue;
                };
                if !seen.insert(path) {
                    continue;
                }
                let location = locations.get(path)?;
                if location.book.module == module {
                    return Some(location.error(detail));
                }
                pending.push(&location.imports);
            }
        }
        None
    }
}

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
        if !self.local.is_empty() {
            return self.diagnostic(error);
        }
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
        if !self.local.is_empty() {
            let origin = position(error)
                .and_then(|p| self.local.get(&p.0))
                .or_else(|| self.local.values().next())
                .unwrap();
            let detail = if position(error).is_some() {
                error.splitn(3, ':').nth(2).unwrap().trim_start()
            } else {
                error
            };
            return format!(
                "{}:{}:{}: proof! {detail}",
                origin.file, origin.line, origin.column
            );
        }
        if position(error).is_some() {
            format!("{}:{error}", self.file)
        } else {
            format!("{} ({})\n{error}", self.file, self.item)
        }
    }

    fn span(&self, session: &Session, error: &str) -> Option<Value> {
        if !self.local.is_empty() {
            let loc = self.local.values().find(|loc| {
                error.starts_with(&format!(
                    "{}:{}:{}: proof! ",
                    loc.file, loc.line, loc.column
                ))
            })?;
            return span(session, &loc.file, loc.line, loc.column, &loc.text);
        }
        let site = error.strip_prefix(&self.file)?.strip_prefix(':')?;
        let (line, column) = position(site)?;
        span(
            session,
            &self.file,
            line,
            column,
            self.text.lines().nth(line - 1)?,
        )
    }
}

pub(crate) trait SiteExt: Sized {
    fn lookup(report: &TargetReport, label: &str) -> Option<Self>;
    fn for_error(report: &TargetReport, label: &str, message: &str) -> Option<Self>;
    fn diagnostic(&self, message: &str) -> String;
    fn span(session: &Session, report: &TargetReport, message: &str) -> Option<Value>;
}

impl SiteExt for FunctionSite {
    fn lookup(report: &TargetReport, label: &str) -> Option<Self> {
        report.function_sites.get(label).cloned()
    }

    // An indexed proof goal points at the macro invocation, even when
    // several invocations share a line or have identical scripts.
    fn for_error(report: &TargetReport, label: &str, message: &str) -> Option<Self> {
        let mut site = Self::lookup(report, label)?;
        let point = message.lines().rev().find_map(|line| {
            line.strip_prefix("proof! at bb")
                .or_else(|| line.strip_prefix("bb"))
                .and_then(|p| p.split_once(']'))
                .map(|(prefix, _)| prefix)
        });
        if let Some(point) = point
            && let Some(sites) = report.proof_sites.get(label)
            && let Some(mark) = sites
                .iter()
                .find(|m| format!("{}[{}", m.point[0], m.point[1]) == point)
        {
            site.file.clone_from(&mark.source.file);
            site.text.clone_from(&mark.source.text);
            site.line = mark.source.line;
            site.column = mark.source.column;
        }
        Some(site)
    }

    fn diagnostic(&self, message: &str) -> String {
        // Omega names scalar expressions in its counterexample. Translate
        // only fields of the input observation, never a callee result.
        let mut result = format!("{}:{}:{}: ", self.file, self.line, self.column);
        for (i, line) in message.lines().enumerate() {
            if i != 0 {
                result.push('\n');
            }
            if let Some((key, slot)) = line.split_once(" := s✝.get ")
                && let Ok(index) = slot.parse::<usize>()
                && let Some(name) = self.inputs.get(index)
            {
                result.push_str(&format!("{key} := input `{name}`"));
            } else if message.contains("proof! at bb")
                || message.contains("unproved verification condition")
            {
                let mut shown = line.to_string();
                for (i, name) in self.inputs.iter().enumerate().rev() {
                    shown = shown.replace(&format!("s✝.get {i}"), &format!("entry({name})"));
                }
                result.push_str(&shown);
            } else {
                result.push_str(line);
            }
        }
        result
    }

    fn span(session: &Session, report: &TargetReport, message: &str) -> Option<Value> {
        let (_, label) = message
            .lines()
            .next()?
            .split_once("contract verification failed for ")?;
        let site = Self::for_error(report, label, message)?;
        span(session, &site.file, site.line, site.column, &site.text)
    }
}

fn span(
    session: &Session,
    file: &str,
    line: usize,
    column: usize,
    captured: &str,
) -> Option<Value> {
    let path = session.root.join(file).canonicalize().ok()?;
    path.strip_prefix(&session.root).ok()?;
    let source = fs::read_to_string(&path).ok()?;
    let mut lines = source.split_inclusive('\n');
    let offset: usize = lines.by_ref().take(line - 1).map(str::len).sum();
    let text = lines.next()?.trim_end_matches(['\n', '\r']);
    // Expanded tokens can have synthetic positions. Only highlight a
    // source line if it is the one that the proof reader actually saw.
    if text != captured {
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

impl Session {
    pub fn function_status(
        &self,
        report: &TargetReport,
        name: &str,
        status: &str,
        detail: &str,
        established: Option<svr_ir::contract::Correctness>,
    ) {
        if self.json {
            let requested = report
                .obligations
                .iter()
                .find(|o| o.name == name)
                .map(|o| o.requested);
            println!(
                "{}",
                json!({"reason":"svr-function","package_id":report.package_id,
                "target":report.target,"name":name,"status":status,"detail":detail,"requested":requested,"established":established,
                "may_unwind": report.functions.iter().find(|f| f.function.name==name).map(|f|f.function.body.signature.may_unwind),
                "specialization": report.functions.iter().find(|f| f.function.name==name).map(|f|&f.specialization)})
            );
        }
    }

    pub fn diagnostic(&self, report: &TargetReport, message: &str) {
        if !self.json {
            return;
        }
        let span = verify::sources(self, report)
            .unwrap_or_default()
            .iter()
            .find_map(|src| src.span(self, message))
            .or_else(|| FunctionSite::span(self, report, message));
        let spans = span.into_iter().collect::<Vec<_>>();
        let event = json!({
            "reason":"compiler-message", "package_id":report.package_id,
            "manifest_path":report.manifest_path, "target":report.target,
            "message":{"$message_type":"diagnostic", "message":message, "level":"error",
                "code":null, "spans":spans, "children":[], "rendered":format!("error: {message}\n")}
        });
        println!("{event}");
    }
}
