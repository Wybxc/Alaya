"""Check each Cargo target under examples with the public command."""
from collections import defaultdict
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[3]
EXAMPLES = ROOT / "examples"


def packages(directory=EXAMPLES):
    """Group manifests by their real Cargo workspace, including nested ones."""
    manifests = set()
    for base, dirs, files in os.walk(directory):
        dirs[:] = [d for d in dirs if d != "target" and not d.startswith(".")]
        if "Cargo.toml" in files:
            manifests.add(Path(base) / "Cargo.toml")
    if not manifests:
        raise RuntimeError("no Cargo examples found")
    workspaces = defaultdict(list)
    while manifests:
        manifest = min(manifests)
        info = json.loads(subprocess.check_output([
            "cargo", "metadata", "--format-version", "1", "--no-deps", "--locked",
            "--manifest-path", manifest
        ], cwd=ROOT))
        workspace = Path(info["workspace_root"])
        for package in info["packages"]:
            path = Path(package["manifest_path"])
            if path in manifests:
                manifests.remove(path)
                workspaces[workspace].append(package)
        # A workspace manifest can itself declare a package. Handle its
        # targets before skipping the manifest of a virtual workspace.
        manifests.discard(workspace / "Cargo.toml")
        if manifest in manifests:
            raise RuntimeError(f"{manifest} is not a member of its Cargo workspace")
    return workspaces


def target_key(package_id, target):
    # A single source can be the entry point of more than one Cargo target.
    return (package_id, tuple(target["kind"]), target["name"], target["src_path"])


def counted(items, label):
    return f"{len(items)} {label}{'' if len(items) == 1 else 's'}"


def check(workspace, group, all_features, *, no_search=False):
    command = ["cargo", "alaya", "check", "--manifest-path", workspace / "Cargo.toml",
               "--locked", "--all-targets", "--deny-unverified", "--keep-going",
               "--message-format=json"]
    if all_features:
        command.append("--all-features")
    if no_search:
        command.append("--no-search")
    expected = set()
    for package in group:
        command.extend(["--package", package["name"]])
        for target in package["targets"]:
            if "custom-build" in target["kind"]:
                continue
            if not all_features and target.get("required-features"):
                continue
            expected.add(target_key(package["id"], target))
    label = "all features" if all_features else "default features"
    print(f"Checking {counted(expected, 'target')} with {label} in {workspace.relative_to(ROOT)}",
          flush=True)
    result = subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE)
    seen, bodies, proofs = set(), set(), set()
    success = False
    for line in result.stdout.splitlines():
        event = json.loads(line)
        reason = event["reason"]
        if reason == "compiler-message" and event["message"]["level"] == "error":
            print(event["message"].get("rendered") or event["message"]["message"], flush=True)
        if reason == "build-finished":
            success = event["success"]
        if reason not in ("svr-function", "alaya-proof"):
            continue
        key = target_key(event["package_id"], event["target"])
        if reason == "svr-function":
            if event["status"] != "Verified":
                raise RuntimeError(f"{key[-1]}: {event['name']} is {event['status']}")
            bodies.add((key, event["name"]))
        else:
            proofs.update((key, event["module"], name) for name in event["theorems"])
            if not event["theorems"]:
                continue
        seen.add(key)
    if result.returncode:
        raise RuntimeError(f"cargo alaya failed in {workspace} ({label})")
    if not success or expected - seen:
        raise RuntimeError(f"incomplete verification, missing {sorted(expected - seen)}")
    print(f"Verified {counted(seen, 'target')} "
          f"({counted(bodies, 'Rust function')}, {counted(proofs, 'proof')})", flush=True)


def main():
    workspaces = packages()
    if not workspaces:
        raise RuntimeError("no Cargo example packages found")
    for workspace, group in sorted(workspaces.items()):
        check(workspace, group, True)
        configurable = [p for p in group if p["features"]]
        if configurable:
            check(workspace, configurable, False)


if __name__ == "__main__":
    try:
        main()
    except RuntimeError as error:
        raise SystemExit(str(error)) from error
