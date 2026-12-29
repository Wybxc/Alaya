"""Shared subprocess boundary for the language integration tests."""
import json
import os
import shutil
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CHECK = ROOT / ".lake/build/bin/alaya-proof"
ELAB = ROOT / "target/debug/alaya-elab"
SOLVE = ROOT / "target/debug/alaya-solve"
QUOTE = ROOT / "target/debug/alaya-quote"


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def run(*args, reject=None, env=None, cwd=ROOT):
    result = subprocess.run(args, text=True, cwd=cwd, env=env, capture_output=True, timeout=600)
    output = result.stdout + result.stderr
    if "PANIC at" in output or (result.returncode != 0 if reject is None else
                                result.returncode != 1 or reject not in output):
        raise RuntimeError((args, result.returncode, reject, output[-2000:]))
    return result.stdout


class KernelBatch:
    """Check independent requests against a single immutable Lean import set."""

    def __init__(self):
        self.requests = []

    def add(self, *args, reject=None):
        self.requests.append(([str(arg) for arg in args], reject))
        return len(self.requests) - 1

    def check(self, folder):
        manifest = folder / "checks.json"
        manifest.write_text(json.dumps([args for args, _ in self.requests]))
        # The verifier cannot invoke a solver or another external tool.
        mixed = any(reject is not None for _, reject in self.requests)
        rows = json.loads(run(ROOT / "tests/.lake/build/bin/test-batch", manifest, env=dict(os.environ, PATH=str(folder)),
                              reject='"error"' if mixed else None))
        require(len(rows) == len(self.requests), "wrong number of independent checks")
        for (args, reject), row in zip(self.requests, rows):
            if reject is None:
                require(row.keys() == {"value"}, (args, row))
            else:
                require(row.keys() == {"error"} and reject in row["error"], (args, reject, row))
        return [row.get("value") for row in rows]


def staged_crate(folder, files):
    # Compile all staged modules in a single rustc process. Each module
    # remains separate even when several cases use the same logical name.
    source = folder / "all.rs"
    source.write_text("".join(f'#[path = {json.dumps(str(f))}] mod case_{i};\n'
                              for i, f in enumerate(files)))
    # Lake's private LLVM must not override rustc's LLVM on macOS.
    env = dict(os.environ)
    env.pop("DYLD_LIBRARY_PATH", None)
    env.pop("LD_LIBRARY_PATH", None)
    manifest = folder / "Cargo.toml"
    manifest.write_text(f"""[workspace]

[package]
name = "staged-books"
version = "0.0.0"
edition = "2024"
publish = false

[lib]
path = "all.rs"

[dependencies]
alaya = {{ path = {json.dumps(str(ROOT / "crates/alaya"))} }}
""")
    # Cargo supplies the dependency search paths for this toolchain.
    # Reuse the workspace resolution, including its proc-macro dependencies.
    shutil.copyfile(ROOT / "Cargo.lock", folder / "Cargo.lock")
    shutil.copyfile(ROOT / "rust-toolchain.toml", folder / "rust-toolchain.toml")
    env["CARGO_TARGET_DIR"] = str(ROOT / "target")
    run("cargo", "metadata", "--offline", "--manifest-path", manifest,
        "--format-version=1", env=env)
    return manifest, env


def compile_rust(folder, files):
    manifest, env = staged_crate(folder, files)
    [report] = json.loads(run("cargo", "alaya", "inspect", "--offline",
                            "--manifest-path", manifest, "--lib", env=env))["targets"]
    captured = {Path(book["file"]).resolve(): book["text"] for book in report["books"]}
    expected = {path.resolve(): path.read_text() for path in files}
    require(len(report["books"]) == len(files) and captured == expected,
            "compiler selected different proof sources")
