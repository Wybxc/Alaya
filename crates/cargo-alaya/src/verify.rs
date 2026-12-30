//! Read only the modules selected by rustc, including cfg and include! expansion.
use crate::{Check, TargetReport, session::Session};
use alaya::Definition;
use alaya::{
    language::{Book, Law, Profile, elaborate_associated, elaborate_module, resolution},
    source::BookSource,
};
use std::{path::Path, process::Command};

pub(crate) struct Source(BookSource);

impl std::ops::Deref for Source {
    type Target = BookSource;
    fn deref(&self) -> &BookSource {
        &self.0
    }
}

pub(crate) fn lake(root: &Path) -> Command {
    let mut cmd = Command::new("lake");
    cmd.current_dir(root)
        .env_remove("LD_LIBRARY_PATH")
        .env_remove("DYLD_LIBRARY_PATH");
    cmd
}

pub(crate) fn sources(session: &Session, report: &TargetReport) -> Check<Vec<Source>> {
    let mut sources = report.books.clone();
    for src in &mut sources {
        for path in
            std::iter::once(&mut src.file).chain(src.local.values_mut().map(|s| &mut s.file))
        {
            if let Ok(file) = session.root.join(&*path).canonicalize()
                && let Ok(short) = file.strip_prefix(&session.root)
            {
                *path = short.display().to_string();
            }
        }
    }
    Ok(sources.into_iter().map(Source).collect())
}

impl Source {
    pub fn definitions(&self, report: &TargetReport, profile: &Profile) -> Check<Vec<Definition>> {
        resolution::resolve(
            report.definitions(),
            &self.definitions,
            profile,
            &self.module,
        )
        .map_err(|e| format!("{} ({}): {e}", self.file, self.item))
    }

    pub fn lower(
        &self,
        profile: &Profile,
        imports: &[Law],
        definitions: &mut Vec<Definition>,
    ) -> Check<(Book, Option<Vec<Law>>)> {
        if self.definitions.len() != definitions.len() {
            return Err(format!(
                "{}: definition imports differ from the installed context",
                self.file
            ));
        }
        let profile = profile.with_definitions(definitions)?;
        let (book, required) = match &self.associated {
            Some(laws) => elaborate_associated(laws, &self.module, &self.text, &profile, imports)
                .map(|(book, required)| (book, Some(required))),
            None => elaborate_module(&self.text, &profile, imports).map(|(book, members)| {
                definitions.extend(members);
                (book, None)
            }),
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

pub fn select(books: &[(&TargetReport, Source)], path: &str) -> Check<String> {
    let candidates = books
        .iter()
        .filter(|(report, source)| source.local.is_empty() && !report.dependency)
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
            let target = &report.target;
            format!(
                "{} ({} {}{})",
                src.path(),
                target["kind"][0].as_str().unwrap_or("target"),
                target["name"].as_str().unwrap_or_default(),
                if report.test { ", test" } else { "" }
            )
        })
        .collect::<Vec<_>>();
    names.sort_unstable();
    Err(format!(
        "{reason} {path}. Choose one of {}",
        names.join(", ")
    ))
}
