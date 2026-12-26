"""Check that Lean, Rust and both lockfiles select one public revision."""
from copy import deepcopy
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = "https://github.com/Wybxc/Alaya.git"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def output(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True).strip()


def check(lake_config, manifest, installed, metadata):
    [package] = [p for p in manifest["packages"] if p["name"] == "alaya"]
    rev = package["rev"]
    require(package["url"] == UPSTREAM and re.fullmatch("[0-9a-f]{40}", rev),
            "Lake needs the public Alaya Git URL and a full commit ID")
    require(package["inputRev"] == rev == installed,
            "Lake revision, manifest and checkout disagree")
    [declaration] = [s for s in lake_config.split("[[require]]")[1:]
                     if s.strip().startswith('name = "alaya"')]
    lines = declaration.split("[[", 1)[0].splitlines()
    require(f'git = "{UPSTREAM}"' in lines and f'rev = "{rev}"' in lines,
            "Lake declaration differs from its resolved manifest")
    origin = f"git+{UPSTREAM}?rev={rev}"
    users = [d["source"] for p in metadata["packages"] if p["id"] in metadata["workspace_members"]
             for d in p["dependencies"] if d["name"] == "alaya"]
    require(users and all(u == origin for u in users), "Cargo declaration differs from Lake")
    for package in ["alaya", "alaya-macros"]:
        sources = [p["source"] for p in metadata["packages"] if p["name"] == package]
        require(sources == [origin + "#" + rev], f"incompatible locked source for {package}")
    return rev


def probe_mismatches(config, manifest, installed, metadata):
    """Isolate each revision check using in-memory copies of the active inputs."""
    stale = ("0" if installed[0] != "0" else "1") + installed[1:]

    def reject(label, lake=config, lock=manifest, checkout=installed, cargo=metadata):
        try:
            check(lake, lock, checkout, cargo)
        except ValueError:
            return
        raise AssertionError(f"accepted stale {label}")

    reject("Lake source", lake=config.replace(installed, stale))
    reject("checkout", checkout=stale)
    lock = deepcopy(manifest)
    next(p for p in lock["packages"] if p["name"] == "alaya")["inputRev"] = stale
    reject("Lake manifest", lock=lock)
    cargo = deepcopy(metadata)
    user = next(d for p in cargo["packages"] if p["id"] in cargo["workspace_members"]
                for d in p["dependencies"] if d["name"] == "alaya")
    user["source"] = user["source"].replace(installed, stale)
    reject("Cargo dependency", cargo=cargo)
    for name in ["alaya", "alaya-macros"]:
        cargo = deepcopy(metadata)
        package = next(p for p in cargo["packages"] if p["name"] == name)
        package["source"] = package["source"].split("#", 1)[0] + "#" + stale
        reject(f"locked {name}", cargo=cargo)


def main():
    config = (ROOT / "lakefile.toml").read_text()
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    installed = output("git", "-C", ".lake/packages/alaya", "rev-parse", "HEAD")
    metadata = json.loads(output("cargo", "metadata", "--locked", "--offline", "--format-version", "1"))
    rev = check(config, manifest, installed, metadata)
    require(not output("git", "-C", ".lake/packages/alaya", "status", "--porcelain",
                       "--", "Alaya", "Alaya.lean", "lakefile.toml", "lean-toolchain"),
            "Alaya checkout has local changes in its Lean sources or build configuration")
    print("Lake and Cargo share Alaya", rev)
    probe_mismatches(config, manifest, installed, metadata)
    print("Rejected all six simulated revision mismatches")


if __name__ == "__main__":
    main()
