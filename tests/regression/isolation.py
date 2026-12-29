"""Cold-build the public tool from a whitelist, then verify an unrelated crate."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from tests.support.replay import require
from tests.support.staging import WORKSPACE, rust_env


def toolchain(dest, env):
    dest.mkdir()
    for name in ("Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "lean-toolchain",
                 "lakefile.toml", "lake-manifest.json", "Alaya.lean", "LifetimeLogic.lean", "Svr.lean"):
        shutil.copyfile(WORKSPACE / name, dest / name)
    for name in ("Alaya", "LifetimeLogic", "Svr", "Checker", "crates"):
        shutil.copytree(WORKSPACE / name, dest / name, ignore=shutil.ignore_patterns(
            ".lake", "target", "tests", "examples", "__pycache__"))
    # Share only pinned third-party packages, never the checkout's .oleans.
    packages = WORKSPACE / ".lake/packages"
    if packages.is_dir():
        (dest / ".lake").mkdir()
        (dest / ".lake/packages").symlink_to(packages, target_is_directory=True)
    subprocess.run(["cargo", "build", "--workspace", "--locked"], cwd=dest, env=env, check=True)
    subprocess.run(["lake", "build"], cwd=dest, env=env, check=True)
    require((dest / ".lake/build/bin/alaya-proof").is_file(), "missing default checker")


def downstream(tool, root, env):
    env["PATH"] = str(tool / "target/debug") + os.pathsep + env["PATH"]
    require(Path(shutil.which("cargo-alaya", path=env["PATH"])).samefile(
        tool / "target/debug/cargo-alaya"), "unexpected verifier")
    src = root / "src"
    src.mkdir(parents=True)
    (root / "Cargo.toml").write_text(f"""[workspace]

[package]
name = "thermostat"
edition = "2024"
version = "0.0.0"

[dependencies]
alaya = {{ path = {json.dumps(str(tool / 'crates/alaya'))} }}
""")
    shutil.copyfile(tool / "Cargo.lock", root / "Cargo.lock")
    shutil.copyfile(tool / "rust-toolchain.toml", root / "rust-toolchain.toml")
    main = src / "lib.rs"
    main.write_text("""
#[alaya::module]
pub mod facts {
    pub fn keep(p: Prop, h: proof!(p)) -> proof!(p) { h }
}

pub fn advance(level: &mut u8) {
    if *level < u8::MAX {
        alaya::proof! { auto() }
        *level += 1;
    }
}

pub mod inlet;
""")
    selector = """
#[alaya::ensures(result <= x && result <= y)]
#[alaya::ensures(result == x || result == y)]
pub fn low(x: i32, y: i32) -> i32 {
    if x < y { x } else { y }
}
"""
    (src / "inlet.rs").write_text(selector)

    def plugin(*args, success=True, cwd=root):
        result = subprocess.run(["cargo", "alaya", *args], cwd=cwd, env=env,
                                text=True, capture_output=True, timeout=600)
        require(result.returncode == (0 if success else 101),
                (args, result.returncode, result.stdout[-1000:], result.stderr[-1000:]))
        return result

    help_text = plugin("--help").stdout
    for command in ("check", "build", "inspect"):
        require(f"  {command} " in help_text, help_text)
    for internal in ("verify", "extract"):
        require("unknown command" in plugin(internal, success=False).stderr, internal)
    [target] = json.loads(plugin("inspect", "--offline", "--lib", "-q").stdout)["targets"]
    require(target["crate"] == "thermostat" and "bindings" not in target, target.keys())

    def check(command, name):
        result = plugin(command, "--lib", "--frozen", "--deny-unverified", "--message-format=json")
        events = [json.loads(line) for line in result.stdout.splitlines()]
        functions = {(e["name"], e["detail"]) for e in events
                     if e["reason"] == "svr-function" and e["status"] == "Verified"}
        require(functions == {("thermostat::advance", "safety"),
                              ("thermostat::" + name, "contract")}, functions)
        proofs = [e["module"] for e in events if e["reason"] == "alaya-proof" and e["theorems"]]
        require(proofs == ["thermostat::facts"], proofs)
        require(events[-1] == {"reason": "build-finished", "success": True}, events[-1])

    check("check", "inlet::low")
    # Rename and move the definition and reverse a comparison without changing
    # its meaning. Then introduce a genuine counterexample at the same path.
    main.write_text(main.read_text().replace("pub mod inlet;", "pub mod sensor { pub mod sample; }"))
    (src / "inlet.rs").unlink()
    (src / "sensor").mkdir()
    relocated = src / "sensor/sample.rs"
    moved = selector.replace("fn low(", "fn floor(").replace("x < y", "y > x")
    relocated.write_text(moved)
    check("build", "sensor::sample::floor")
    # Use a second workspace and an aliased path dependency. The consuming
    # workspace selects only its own targets. It imports one proof and one
    # Rust contract from the same library.
    client = root.parent / "reader"
    (client / "src").mkdir(parents=True)
    (client / "Cargo.toml").write_text(f"""[workspace]
[package]
name = "readout"
edition = "2024"
version = "0.0.0"

[dependencies]
alaya = {{ path = {json.dumps(str(tool / 'crates/alaya'))} }}
gauge = {{ package = "thermostat", path = {json.dumps(str(root))} }}

[package.metadata.alaya.logic.imports]
facts = {{ crate = "thermostat" }}
""")
    (client / "src/lib.rs").write_text("""
#[alaya::module]
pub mod preservation {
    pub fn retain(p: Prop, h: proof!(p)) -> proof!(p && p) { (facts::keep(p, h), h) }
}

#[alaya::ensures(result <= a)]
pub fn read(a: i32, b: i32) -> i32 {
    gauge::sensor::sample::floor(a, b)
}
""")
    for name in ("rust-toolchain.toml", "Cargo.lock"):
        shutil.copyfile(root / name, client / name)
    subprocess.run(["cargo", "check", "--offline"], env=env, cwd=client, check=True)
    checked = plugin("build", "--frozen", "--lib", "--deny-unverified", "--message-format=json",
                     cwd=client)
    events = [json.loads(line) for line in checked.stdout.splitlines()]
    require([e["name"] for e in events if e["reason"] == "svr-function"] == ["readout::read"],
            "implicit providers leaked into the root set")
    require([e["module"] for e in events if e["reason"] == "alaya-proof"] == ["readout::preservation"],
            "implicit proof modules leaked into the root set")
    output = client / "target/alaya/contracts/readout/lib.json"
    published = output.read_bytes()
    names = [f["name"] for f in json.loads(published)["functions"]]
    require(names == ["thermostat::sensor::sample::floor", "readout::read"], names)

    relocated.write_text(moved.replace("y > x", "y < x"))
    bad = plugin("--lib", "--frozen", "--deny-unverified", success=False)
    require("contract verification failed for thermostat::sensor::sample::floor" in bad.stderr,
            bad.stderr[-1200:])
    # The cached proof and the provider's unchanged public postcondition
    # cannot hide a change to its implementation.
    stale = plugin("build", "--lib", "--frozen", success=False, cwd=client)
    require("contract verification failed for thermostat::sensor::sample::floor" in stale.stderr,
            stale.stderr[-1200:])
    require(output.read_bytes() == published, "a failed build replaced verified artifacts")
    print("Verified relocation, local path linking and rejection of stale results across workspaces.")


def main():
    env = rust_env()
    for key in ("ALAYA_HOME", "CARGO_TARGET_DIR", "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT",
                "LAKE_HOME", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(key, None)
    with tempfile.TemporaryDirectory(prefix="svr-isolation-") as directory:
        base = Path(directory)
        tool = base / "tool"
        toolchain(tool, env)
        downstream(tool, base / "consumer", env)


if __name__ == "__main__":
    main()
