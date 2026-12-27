//! Portable packages contain only logical data. Never take a checker,
//! solver, native name or command from a dependency.
use crate::{
    Check,
    session::{Session, write},
};
use alaya::{
    Definition,
    language::{Book, Evidence, Interface, Law, Profile},
};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

const FORMAT: &str = "alaya/archive/1";

#[derive(Deserialize, Serialize, PartialEq)]
#[serde(deny_unknown_fields)]
struct Entry {
    imports: Vec<String>,
    without: Vec<String>,
    interface: Option<Interface>,
    implements: Option<Vec<Law>>,
    definitions: Vec<Definition>,
    program: Value,
    evidence: Option<Evidence>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Archive {
    format: String,
    modules: Vec<Entry>,
}

#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
pub(crate) enum Import {
    File(PathBuf),
    Target {
        #[serde(rename = "crate")]
        krate: String,
        module: Option<String>,
    },
}

pub(crate) fn destination(root: &Path, krate: &str, path: &str) -> Check<PathBuf> {
    let mut file = root.to_path_buf();
    for part in std::iter::once(krate).chain(path.split("::")) {
        if part.is_empty()
            || !part
                .chars()
                .all(|c| c.is_alphanumeric() || "_-#".contains(c))
        {
            return Err(format!("invalid component {part:?} in proof module path"));
        }
        file.push(part);
    }
    Ok(file.with_extension("json"))
}

impl Import {
    pub fn path(&self, session: &Session, dir: &Path, name: &str) -> Check<PathBuf> {
        match self {
            Self::File(file) => Ok(dir.join(file)),
            Self::Target { krate, module } => destination(
                &session.artifacts(),
                krate,
                module.as_deref().unwrap_or(name),
            ),
        }
    }
}

/// Merge diamonds only when the entire checked input is identical. A
/// public signature is an elaboration hint. Lean checks each implementation
/// against the client's basis again before any theorem can be used.
impl Archive {
    pub fn open(
        paths: &BTreeMap<String, PathBuf>,
        outputs: &Outputs,
        profile: &mut Profile,
    ) -> Check<(Self, Vec<Law>)> {
        let mut modules = Vec::new();
        let mut seen = BTreeMap::new();
        let mut laws = Vec::new();
        for (expected, path) in paths {
            let data = outputs.read(path)?;
            let dependency: Self =
                serde_json::from_slice(&data).map_err(|e| format!("{}: {e}", path.display()))?;
            if dependency.format != FORMAT
                || dependency
                    .modules
                    .last()
                    .and_then(|u| u.interface.as_ref())
                    .is_none_or(|h| &h.module != expected)
            {
                return Err(format!("{} does not export {expected}", path.display()));
            }
            let mut local = BTreeSet::new();
            for entry in dependency.modules {
                let api = entry
                    .interface
                    .as_ref()
                    .ok_or("archive contains a private module")?;
                if entry.imports.iter().any(|id| !local.contains(id))
                    || !local.insert(api.module.clone())
                {
                    return Err(format!(
                        "duplicate, forward or missing import in {}",
                        api.module
                    ));
                }
                if let Some(index) = seen.get(&api.module) {
                    if modules[*index] != entry {
                        return Err(format!("conflicting implementations of {}", api.module));
                    }
                    continue;
                }
                let exported = api.import(profile)?;
                if paths.contains_key(&api.module) {
                    laws.extend(exported);
                }
                seen.insert(api.module.clone(), modules.len());
                modules.push(entry);
            }
        }
        Ok((
            Self {
                format: FORMAT.into(),
                modules,
            },
            laws,
        ))
    }

    pub fn append(
        &mut self,
        imports: Vec<String>,
        without: Vec<String>,
        interface: Option<Interface>,
        definitions: Vec<Definition>,
        implements: Option<Vec<Law>>,
        book: &Book,
    ) -> Check<()> {
        self.modules.push(Entry {
            imports,
            without,
            definitions: if interface.is_some() {
                vec![]
            } else {
                definitions
            },
            interface,
            implements,
            program: serde_json::to_value(book).map_err(|e| e.to_string())?,
            evidence: None,
        });
        Ok(())
    }

    pub fn submit(&mut self, evidence: Evidence) {
        self.modules.last_mut().unwrap().evidence = Some(evidence);
    }
}

/// Stage artifacts privately. A failed target cannot publish an incomplete
/// build or overwrite the last successful interface.
#[derive(Default)]
pub(crate) struct Outputs {
    staged: BTreeMap<PathBuf, (PathBuf, bool)>,
    failed: BTreeSet<PathBuf>,
}

impl Outputs {
    pub fn stage(
        &mut self,
        session: &Session,
        dest: PathBuf,
        value: &impl Serialize,
        publish: bool,
    ) -> Check<()> {
        if self.staged.contains_key(&dest) {
            return Err(format!(
                "ambiguous output {}. Select one Cargo configuration",
                dest.display()
            ));
        }
        let tmp = session
            .scratch
            .join(format!("artifact-{}.json", self.staged.len()));
        write(&tmp, value)?;
        self.staged.insert(dest, (tmp, publish));
        Ok(())
    }

    pub fn block(&mut self, dest: PathBuf) {
        self.failed.insert(dest);
    }

    pub fn read(&self, path: &Path) -> Check<Vec<u8>> {
        if self.failed.contains(path) {
            return Err(format!("depends on failed interface {}", path.display()));
        }
        fs::read(self.staged.get(path).map_or(path, |(tmp, _)| tmp.as_path())).map_err(|e| {
            format!(
                "{}: {e}. Build the proof dependency with `cargo alaya build`",
                path.display()
            )
        })
    }

    pub fn publish(self, session: &Session) -> Check<()> {
        for (dest, (tmp, publish)) in self.staged {
            if !publish {
                continue;
            }
            fs::create_dir_all(dest.parent().unwrap())
                .and_then(|_| fs::rename(tmp, &dest))
                .map_err(|e| format!("{}: {e}", dest.display()))?;
            session.status(format_args!("Published {}", dest.display()));
            if session.json {
                println!(
                    "{}",
                    serde_json::json!({"reason":"alaya-artifact","filename":dest})
                );
            }
        }
        Ok(())
    }
}
