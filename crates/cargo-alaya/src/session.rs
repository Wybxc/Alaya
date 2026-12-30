//! One Cargo workspace and its temporary files for the duration of a command.
use crate::Check;
use serde_json::Value;
use std::{
    cell::{Cell, RefCell},
    collections::HashMap,
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    time::{SystemTime, UNIX_EPOCH},
};

#[derive(serde::Deserialize)]
struct Failure {
    diagnostic: String,
}

pub fn output(command: &mut Command) -> Check<String> {
    let out = command.output().map_err(|e| format!("{command:?}: {e}"))?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let panic = command.get_program() == "lake"
        && (stdout.contains("PANIC at ") || stderr.contains("PANIC at "));
    if !out.status.success() || panic {
        if !panic
            && stderr.is_empty()
            && let Ok(Failure { diagnostic }) = serde_json::from_str(&stdout)
        {
            return Err(diagnostic);
        }
        if command.get_program() == "lake" && !panic {
            // Preserve the first Lean diagnostic and its continuation. Downstream
            // missing constants often just mean a book was never installed.
            let mut lines = stdout
                .lines()
                .chain(stderr.lines())
                .skip_while(|s| !s.starts_with("error: "));
            if let Some(first) = lines.next() {
                let detail = lines
                    .take_while(|s| !s.starts_with("error: ") && !s.starts_with("info: "))
                    .take(16)
                    .collect::<Vec<_>>()
                    .join("\n");
                return Err(format!("{first}\n{detail}").trim_end().to_owned());
            }
        }
        if command.get_program() == Path::new(env!("ALAYA_SYSROOT")).join("bin/cargo")
            && !stderr.is_empty()
        {
            return Err(stderr
                .trim_end()
                .trim_start_matches("error: ")
                .replace("Usage: cargo build", "Usage: cargo alaya"));
        }
        return Err(format!("{command:?} failed\n{}{}", stdout, stderr));
    }
    String::from_utf8(out.stdout).map_err(|e| e.to_string())
}

// The compiler embedded in the wrapper and the compiler building its
// dependencies must agree on the rustc metadata format. An installed
// subcommand may have been launched by a different Cargo.
pub fn nightly(tool: impl AsRef<std::ffi::OsStr>) -> Command {
    let root = Path::new(env!("ALAYA_SYSROOT"));
    let mut cmd = Command::new(tool);
    cmd.env("RUSTUP_TOOLCHAIN", root)
        .env("RUSTC", root.join("bin/rustc"))
        .env("RUSTDOC", root.join("bin/rustdoc"));
    cmd
}

pub fn cargo() -> Command {
    nightly(Path::new(env!("ALAYA_SYSROOT")).join("bin/cargo"))
}

pub fn read<T: serde::de::DeserializeOwned>(path: &Path) -> Check<T> {
    let bytes = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    serde_json::from_slice(&bytes).map_err(|e| format!("{}: {e}", path.display()))
}

pub fn write(path: &Path, value: &impl serde::Serialize) -> Check<()> {
    // Nested proof terms can be very deep. Avoid quadratic indentation in archives.
    let mut json = serde_json::to_vec(value).map_err(|e| e.to_string())?;
    json.push(b'\n');
    fs::write(path, json).map_err(|e| format!("{}: {e}", path.display()))
}

pub(crate) struct Package {
    pub manifest: PathBuf,
    pub logic: Value,
}

pub struct Session {
    pub root: PathBuf,
    pub scratch: PathBuf,
    pub invocation: Cell<usize>,
    pub quiet: bool,
    pub verbose: bool,
    pub json: bool,
    pub(crate) packages: HashMap<String, Package>,
    // Do not put providers from other workspaces in the root package set.
    external_logic: RefCell<HashMap<(String, PathBuf), Value>>,
}

impl Drop for Session {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.scratch);
    }
}

impl Session {
    pub fn new(args: &[String]) -> Check<Self> {
        let mut metadata = cargo();
        metadata.args(["metadata", "--format-version=1", "--no-deps"]);
        let mut target_dir = None;
        let mut json = false;
        let mut it = args.iter();
        while let Some(option) = it.next() {
            match option.as_str() {
                "--message-format" => {
                    json |= it
                        .next()
                        .ok_or("missing message format")?
                        .split(',')
                        .any(|s| s.starts_with("json"));
                }
                s if s.starts_with("--message-format=") => {
                    json |= s["--message-format=".len()..]
                        .split(',')
                        .any(|s| s.starts_with("json"));
                }
                "-m" | "--manifest-path" | "--config" | "-Z" => {
                    metadata.arg(option).arg(
                        it.next()
                            .ok_or_else(|| format!("missing value for {option}"))?,
                    );
                }
                "--target-dir" => {
                    target_dir = Some(it.next().ok_or("missing target directory")?.as_str());
                }
                s if s.starts_with("--target-dir=") => target_dir = s.strip_prefix("--target-dir="),
                "--locked" | "--offline" | "--frozen" => {
                    metadata.arg(option);
                }
                s if s.starts_with("--manifest-path=")
                    || s.starts_with("--config=")
                    || s.starts_with("-m")
                    || s.starts_with("-Z") =>
                {
                    metadata.arg(option);
                }
                _ => {}
            }
        }
        let meta: Value =
            serde_json::from_str(&output(&mut metadata)?).map_err(|e| e.to_string())?;
        let root = PathBuf::from(
            meta["workspace_root"]
                .as_str()
                .ok_or("missing workspace root")?,
        );
        let target = target_dir
            .or_else(|| meta["target_directory"].as_str())
            .ok_or("missing target directory")?;
        let out = std::path::absolute(target)
            .map_err(|e| e.to_string())?
            .join("alaya");
        let mut packages = HashMap::new();
        for package in meta["packages"]
            .as_array()
            .ok_or("missing Cargo packages")?
        {
            let id = package["id"].as_str().ok_or("missing Cargo package id")?;
            let manifest = package["manifest_path"]
                .as_str()
                .ok_or("missing package manifest")?;
            packages.insert(
                id.to_owned(),
                Package {
                    manifest: manifest.into(),
                    logic: package["metadata"]["alaya"]["logic"].clone(),
                },
            );
        }
        fs::create_dir_all(&out).map_err(|e| e.to_string())?;
        let now = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|e| e.to_string())?;
        let scratch = out.join(format!("run-{}-{}", std::process::id(), now.as_nanos()));
        fs::create_dir(&scratch).map_err(|e| e.to_string())?;
        Ok(Self {
            root,
            scratch,
            invocation: Cell::new(0),
            json,
            packages,
            external_logic: RefCell::default(),
            quiet: args.iter().any(|a| matches!(a.as_str(), "-q" | "--quiet")),
            verbose: args.iter().any(|a| {
                a == "--verbose"
                    || a.strip_prefix("-v")
                        .is_some_and(|s| s.bytes().all(|c| c == b'v'))
            }),
        })
    }

    /// A local path dependency may have a different workspace root. Read
    /// its declared logic only if a referenced proof actually needs it.
    pub(crate) fn logic(&self, id: &str, manifest: &Path) -> Check<Value> {
        if let Some(package) = self.packages.get(id) {
            return Ok(package.logic.clone());
        }
        let key = (id.to_owned(), manifest.to_path_buf());
        if let Some(logic) = self.external_logic.borrow().get(&key) {
            return Ok(logic.clone());
        }
        let metadata = output(
            cargo()
                .args([
                    "metadata",
                    "--format-version=1",
                    "--no-deps",
                    "--offline",
                    "--manifest-path",
                ])
                .arg(manifest),
        )?;
        let result: Value = serde_json::from_str(&metadata).map_err(|e| e.to_string())?;
        let package = result["packages"]
            .as_array()
            .into_iter()
            .flatten()
            .find(|p| {
                p["id"] == id
                    && p["manifest_path"]
                        .as_str()
                        .is_some_and(|p| Path::new(p) == manifest)
            })
            .ok_or_else(|| format!("Cargo did not identify {id} in {}", manifest.display()))?;
        let logic = package["metadata"]["alaya"]["logic"].clone();
        self.external_logic.borrow_mut().insert(key, logic.clone());
        Ok(logic)
    }

    pub fn artifacts(&self) -> PathBuf {
        self.scratch.parent().unwrap().join("interfaces")
    }

    pub fn status(&self, message: impl std::fmt::Display) {
        if !self.quiet {
            eprintln!("{message}");
        }
    }
}
