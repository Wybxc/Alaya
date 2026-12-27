//! Read only the modules selected by rustc, including cfg and include! expansion.
use crate::{Check, session::Session};
use alaya::Definition;
use alaya::language::{Associated, Book, Law, Profile, elaborate};
use serde::Deserialize;
use serde_json::Value;
use std::{path::Path, process::Command};

#[derive(Deserialize)]
pub(crate) struct Source {
    pub file: String,
    pub item: String,
    module: String,
    pub text: String,
    definitions: Vec<String>,
    associated: Option<Associated>,
}

pub(crate) fn lake(root: &Path) -> Command {
    let mut cmd = Command::new("lake");
    cmd.current_dir(root)
        .env_remove("LD_LIBRARY_PATH")
        .env_remove("DYLD_LIBRARY_PATH");
    cmd
}

pub(crate) fn sources(session: &Session, report: &Value) -> Check<Vec<Source>> {
    let mut sources: Vec<Source> =
        serde_json::from_value(report["books"].clone()).map_err(|e| e.to_string())?;
    for src in &mut sources {
        if let Ok(file) = session.root.join(&src.file).canonicalize()
            && let Ok(short) = file.strip_prefix(&session.root)
        {
            src.file = short.display().to_string();
        }
    }
    Ok(sources)
}

impl Source {
    pub fn path(&self) -> &str {
        self.item.strip_suffix("::BOOK").unwrap_or(&self.item)
    }

    pub fn definitions(&self, report: &Value, profile: &Profile) -> Check<Vec<Definition>> {
        crate::definitions::resolve(report, &self.definitions, profile, &self.module)
            .map_err(|e| format!("{} ({}): {e}", self.file, self.item))
    }

    pub fn lower(
        &self,
        profile: &Profile,
        imports: &[Law],
        definitions: &[Definition],
    ) -> Check<(Book, Option<Vec<Law>>)> {
        if self.definitions.len() != definitions.len() {
            return Err(format!(
                "{}: definition imports differ from the installed context",
                self.file
            ));
        }
        let profile = profile.with_definitions(definitions)?;
        let (book, required) = match &self.associated {
            Some(laws) => laws
                .elaborate(&self.module, &self.text, &profile, imports)
                .map(|(book, required)| (book, Some(required))),
            None => elaborate(&self.text, &profile, imports).map(|book| (book, None)),
        }
        .map_err(|e| self.diagnostic(&e))?;
        if book.module != self.module {
            return Err(format!("source module does not match {}", self.item));
        }
        Ok((book, required))
    }
}

/// While collecting Cargo reports, keep every possible match. Exact
/// preference and ambiguity reporting belong to the final target set.
pub fn candidate(module: &str, path: &str) -> bool {
    if let Some(local) = path.strip_prefix("crate::") {
        module.split_once("::").is_some_and(|(_, p)| p == local)
    } else {
        module == path || module.strip_suffix(path).is_some_and(|p| p.ends_with("::"))
    }
}

pub fn select(books: &[(&Value, Source)], path: &str) -> Check<String> {
    let candidates = books
        .iter()
        .filter(|(report, _)| report["dependency"] != true)
        .collect::<Vec<_>>();
    let exact = candidates.iter().any(|(_, s)| s.path() == path);
    let mut matches = candidates
        .iter()
        .enumerate()
        .filter_map(|(i, (_, s))| {
            let selected = if exact {
                s.path() == path
            } else {
                candidate(s.path(), path)
            };
            selected.then_some(i)
        })
        .collect::<Vec<_>>();
    let reason = match matches.as_slice() {
        [i] => return Ok(candidates[*i].1.path().to_owned()),
        [] if candidates.is_empty() => {
            return Err(format!(
                "no active proof module {path} in the selected Cargo targets"
            ));
        }
        [] => {
            matches.extend(0..candidates.len());
            "no active proof module"
        }
        _ => "ambiguous proof module",
    };
    let mut names = matches
        .into_iter()
        .map(|i| {
            let (report, src) = &candidates[i];
            let target = &report["target"];
            format!(
                "{} ({} {}{})",
                src.path(),
                target["kind"][0].as_str().unwrap_or("target"),
                target["name"].as_str().unwrap_or_default(),
                if report["test"] == true { ", test" } else { "" }
            )
        })
        .collect::<Vec<_>>();
    names.sort_unstable();
    Err(format!(
        "{reason} {path}. Choose one of {}",
        names.join(", ")
    ))
}
