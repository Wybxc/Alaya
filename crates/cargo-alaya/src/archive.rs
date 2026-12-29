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

#[derive(Deserialize, Serialize, PartialEq)]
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

/// A Cargo name depends on the current compilation. A file is an
/// explicit request for an independently replayable snapshot.
pub(crate) enum Origin {
    File(PathBuf),
    Workspace(PathBuf),
}

impl Import {
    pub fn resolve(&self, session: &Session, dir: &Path, name: &str) -> Check<Origin> {
        match self {
            Self::File(file) => Ok(Origin::File(dir.join(file))),
            Self::Target { krate, module } => destination(
                &session.artifacts(),
                krate,
                module.as_deref().unwrap_or(name),
            )
            .map(Origin::Workspace),
        }
    }
}

/// Merge diamonds only when the entire checked input is identical. A
/// public signature is an elaboration hint. Lean checks each implementation
/// against the client's basis again before any theorem can be used.
impl Archive {
    pub fn open(
        paths: &BTreeMap<String, Origin>,
        outputs: &Outputs,
        profile: &mut Profile,
    ) -> Check<(Self, Vec<Law>)> {
        let mut modules = Vec::new();
        let mut seen = BTreeMap::new();
        let mut laws = Vec::new();
        for (expected, origin) in paths {
            let (path, data) = match origin {
                Origin::File(path) => (
                    path,
                    fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?,
                ),
                Origin::Workspace(path) => (path, outputs.read(path)?),
            };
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

    /// A previously solved dependency may carry a complete proposal for
    /// this exact input. Never reuse its declarations or verification result.
    pub fn recover_answers(&mut self, file: &Path) {
        let Some(mut old) = fs::read(file)
            .ok()
            .and_then(|data| serde_json::from_slice::<Self>(&data).ok())
        else {
            return;
        };
        if let Some(answers) = old.modules.last_mut().and_then(|m| m.evidence.take())
            && old == *self
        {
            self.submit(answers);
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Publication {
    Private,
    Artifact,
    Clients,
    ClientProofs,
}

/// Stage artifacts privately. Provisional dependencies can only be read
/// back as inputs to another replay. Only checked roots may be published.
#[derive(Default)]
pub(crate) struct Outputs {
    staged: BTreeMap<PathBuf, (PathBuf, Publication)>,
    failed: BTreeSet<PathBuf>,
}

impl Outputs {
    pub fn stage(
        &mut self,
        session: &Session,
        dest: PathBuf,
        value: &impl Serialize,
        publish: Publication,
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
        if matches!(publish, Publication::ClientProofs) {
            // Proof terms are flat DAGs with many small array nodes.
            let bytes = serde_json::to_vec(value).map_err(|e| e.to_string())?;
            fs::write(&tmp, bytes).map_err(|e| format!("{}: {e}", tmp.display()))?;
        } else {
            write(&tmp, value)?;
        }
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
        let (tmp, _) = self.staged.get(path).ok_or_else(|| format!(
            "missing active workspace proof for {}. Check the Cargo dependency, module name and features, or import an archive by path",
            path.display()
        ))?;
        fs::read(tmp).map_err(|e| format!("{}: {e}", path.display()))
    }

    pub fn publish(self, session: &Session) -> Check<()> {
        for (dest, (tmp, publish)) in self.staged {
            let reason = match publish {
                Publication::Private => continue,
                Publication::Artifact => "alaya-artifact",
                Publication::Clients => "alaya-clients",
                Publication::ClientProofs => "alaya-client-proofs",
            };
            // Keep a compiled client's Lake input byte-for-byte stable when
            // only the implementation or rustc disambiguator has changed.
            let unchanged = matches!(publish, Publication::Clients | Publication::ClientProofs)
                && dest.is_file()
                && !dest.is_symlink()
                && fs::read(&dest).is_ok_and(|old| fs::read(&tmp).is_ok_and(|new| old == new));
            if !unchanged {
                fs::create_dir_all(dest.parent().unwrap())
                    .and_then(|_| fs::rename(tmp, &dest))
                    .map_err(|e| format!("{}: {e}", dest.display()))?;
            }
            session.status(format_args!("Published {}", dest.display()));
            if session.json {
                println!("{}", serde_json::json!({"reason":reason,"filename":dest}));
            }
        }
        Ok(())
    }
}
