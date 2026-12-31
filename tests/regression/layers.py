"""Check package ownership, the resolved tool graph and public entry points."""
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import tomllib

from tests.integration.examples.verify import packages
from tests.support.replay import ROOT, require

# Allowed local dependencies, including optional features and build dependencies.
CRATES = {
    "alaya-ir": set(),
    "alaya-elab": {"alaya-ir"},
    "alaya-search": {"alaya-ir"},
    "alaya-macros": {"alaya-elab"},
    "alaya": {"alaya-ir", "alaya-elab", "alaya-search", "alaya-macros"},
    "svr-ir": {"alaya-ir"},
    "svr-rustc": {"alaya-elab", "svr-ir"},
    "cargo-alaya": {"alaya", "svr-ir", "svr-rustc"},
}
MODULES = {
    "Alaya": ("Alaya",),
    "LifetimeLogic": ("LifetimeLogic", "Noel"),
    "Svr": ("Svr", "Alaya", "LifetimeLogic", "Noel", "Jingle"),
    "Svr/Rust": ("Svr.Rust",),
    "Svr/Semantics": ("Svr.Rust", "Svr.Semantics"),
    "Svr/Semantics/Radium": ("Svr.Semantics.Radium",),
    "Svr/Spec/Contract": (),
    "Svr/Spec/Correctness": (),
    "Svr/Spec/HeapEffect": (),
    "Svr/Spec/Assertion": ("Svr.Semantics.Scalar",),
    "Svr/Spec/PredicateSite": ("Svr.Rust",),
    "Svr/Spec/Annotation": ("Svr.Spec.PredicateSite", "Svr.Spec.Assertion", "Alaya.Language.IR"),
    "Svr/Spec/Facts": ("Svr.Rust",),
    "Svr/Spec/Sites": ("Svr.Rust",),
    "Svr/Protocol": ("Svr.Protocol", "Svr.Rust", "Svr.Spec", "Alaya"),
    "Svr/Logic/Memory/Region": ("Svr.Semantics.Radium.Region",),
    "Svr/Logic/Memory/Allocation": ("Svr.Logic.Memory.Region",),
    "Svr/Logic/Memory/Fields": ("Svr.Logic.Memory.Allocation", "Svr.Semantics.Frame"),
    "Svr/Logic/Memory/Interpretation": ("Svr.Logic.Memory.Fields", "Noel.Ghost", "Noel.Vault"),
    "Svr/Logic/Memory/PointsTo": ("Svr.Logic.Memory.Interpretation",),
    "Svr/Logic/Memory/Pointer": ("Svr.Logic.Memory.PointsTo", "Svr.Semantics.Place"),
    "Svr/Logic/Memory/Survival": ("Svr.Logic.Typing.Ownership",),
    "Svr/Logic/Memory/Frame": ("Svr.Logic.Memory.Survival",),
    "Svr/Logic/Memory/Dynamic": ("Svr.Logic.Memory.Frame",),
    "Svr/Logic/Types": ("Svr.Logic.Types", "Svr.Logic.Typing.Interface", "LifetimeLogic.Loan",
                        "Noel.Core.BI"),
    "Svr/Logic/Places": ("Svr.Logic.Places", "Svr.Logic.Types", "Svr.Logic.Typing.Ownership",
                         "LifetimeLogic.Noel.Borrow", "LifetimeLogic.Soundness", "Svr.Semantics.State"),
    "Svr/Logic/Typing/Ownership": ("Svr.Logic.Memory.PointsTo", "Svr.Logic.Typing.Entry"),
    "Svr/Logic/Typing/Call": ("Svr.Logic.Memory.Frame",),
    "Svr/Logic/Typing/Objects": ("Svr.Logic.Memory.Fields",),
    "Svr/Logic/Memory/Selection": ("Svr.Logic.Memory.Fields", "Svr.Semantics.Step"),
    "Svr/Logic/Typing/Result": ("Svr.Logic.Typing.Placement",),
    "Svr/Logic/Typing/Placement": ("Svr.Logic.Memory.Selection", "Svr.Logic.Typing.Objects"),
    "Svr/Logic/Derived/Observation": ("Svr.Logic.Typing.Placement",),
    "Svr/Logic/Typing/Budget": ("Svr.Semantics.Program",),
    "Svr/Logic/Typing/Interface": ("Svr.Logic.Derived.Observation", "Svr.Semantics.Run",
                                   "Svr.Logic.Typing.Budget"),
    "Svr/Logic/Typing/Entry": ("Svr.Logic.Typing.Interface",),
    "Svr/Logic/Typing/Statement": ("Svr.Logic.Borrow.Protocol", "Svr.Logic.Derived.Primitive"),
    "Svr/Logic/Typing/Block": ("Svr.Logic.Typing.Statement", "Svr.Logic.Borrow.Execution"),
    "Svr/Logic/Typing/Function": ("Svr.Logic.Program.Spec",),
    "Svr/Logic/Typing/Operand": ("Svr.Logic.Types.Basic",),
    "Svr/Logic/Derived/Primitive": ("Svr.Logic.Typing.Entry", "Svr.Logic.Typing.Result",
                                    "Svr.Logic.Typing.Operand"),
    "Svr/Logic/Derived/Return": ("Svr.Logic.Derived.Primitive",),
    "Svr/Logic/Borrow": ("Svr.Logic.Borrow", "Svr.Rust", "Svr.Semantics", "Svr.Spec.Facts",
                         "Svr.Spec.Sites", "LifetimeLogic", "Svr.Logic.Derived.Observation",
                         "Svr.Logic.Places.State"),
    "Svr/Logic/Program": ("Svr.Logic.Program", "Svr.Logic.Places", "Svr.Logic.Borrow.Noel", "Svr.Semantics",
                          "Svr.Logic.Typing.Call", "Svr.Logic.Typing.Block", "Svr.Logic.Typing.Function", "Svr.Logic.Derived.Return", "Svr.Spec.Public",
                          "Svr.Spec.Correctness", "Svr.Spec.Assertion", "LifetimeLogic.Noel", "Noel", "Alaya.Language.Audit", "Alaya.BI.Logic"),
    "Svr/Logic/Program/Correctness": ("Svr.Spec.Correctness", "Svr.Logic.Program.World"),
    "Svr/Logic/Program/Funding": ("Svr.Spec.HeapEffect", "Svr.Logic.Typing.Entry", "Svr.Logic.Memory.Dynamic"),
    "Svr/Logic/Program/Dynamic": ("Svr.Logic.Memory.Dynamic", "Svr.Logic.Program.World"),
    "Svr/Logic/Program/Heap": ("Svr.Logic.Program.Suspension", "Svr.Logic.Program.Dynamic", "Svr.Logic.Places.Box"),
    "Svr/Logic/Program/Assertion": ("Svr.Logic.Program.Funding", "Svr.Logic.Program.Heap",
                                    "Svr.Logic.Memory.Buffer", "Svr.Logic.Program.Spec", "Alaya.Language.Audit"),
    "Svr/Logic/Program/Buffer": ("Svr.Logic.Program.Allocation", "Alaya.Language.Audit"),
    "Svr/Logic/Program/Copy": ("Svr.Logic.Program.Buffer", "Svr.Logic.Memory.Copy", "Alaya.Language.Audit"),
    "Svr/Logic/Program/SharedCode": ("Svr.Logic.Program.SharedFrame", "Svr.Logic.Typing.Block",
                                     "Svr.Logic.Derived.Return"),
    "Svr/Logic/Program/Sharing": ("Svr.Logic.Program.Interleaving",),
    "Svr/Logic/Program/SharedFrame": ("Svr.Logic.Program.Sharing", "Svr.Logic.Program.Funding"),
    "Svr/Logic/Program/Pool": ("Svr.Logic.Program.World", "Svr.Spec.Correctness"),
    "Svr/Logic/Program/Interleaving": ("Svr.Logic.Program.Pool", "Svr.Logic.Program.Concurrent",
                                      "Svr.Logic.Program.Adequacy"),
    "Svr/Logic/Program/Concurrent": ("Svr.Logic.Program.Access", "Noel.Vault.Invariant"),
    "Svr/Logic/Program/Allocation": ("Svr.Logic.Program.Assertion",),
    "Svr/Logic/Program/Box": ("Svr.Logic.Program.Allocation",),
    "Svr/Logic/Program/Scope": ("Svr.Logic.Program.Correctness",),
    "Svr/Logic/Program/Rules": ("Svr.Logic.Program.Scope",),
    "Svr/Logic/Program/Progress": ("Svr.Logic.Program.Adequacy", "Svr.Semantics.ABI"),
    "Svr/Logic/Program/Function": ("Svr.Logic.Program.Rules", "Svr.Logic.Derived.Return",
                                   "Svr.Logic.Typing.Block", "Svr.Spec.Public"),
    "Svr/Logic/Program/Frame": ("Svr.Logic.Program.Function", "Svr.Logic.Program.Context"),
    "Svr/Logic/Program/View": ("Svr.Logic.Program.Frame", "Svr.Spec.Assertion",
                               "Svr.Logic.Places.Ownership"),
    "Svr/Logic/Program/Context": ("Svr.Logic.Program.Rules", "Alaya.BI.Logic"),
    "Svr/Logic/Program/Call": ("Svr.Logic.Program.Frame",),
    "Alaya/BI": ("Alaya.BI", "Alaya.Language.Basis", "Noel.Core.BI"),
    "Svr/Logic/Program/Spec": ("Svr.Logic.Program.Rules", "Alaya.BI.Logic"),
    "Svr/Logic/Program/Recursion": ("Svr.Logic.Program.Call", "Svr.Logic.Program.Spec"),
    "Svr/Logic/Program/Provides": ("Svr.Logic.Program.Call",),
    "Svr/Link/Binding": ("Svr.Logic.Program.Provides",),
    "Svr/Link/Recursive": ("Svr.Link.Calls", "Alaya.Language.Audit"),
    "Svr/Link/Calls": ("Svr.Link.Binding", "Svr.Logic.Program.Recursion"),
    "Svr/Logic/Program/Implementation": ("Svr.Logic.Program.Adequacy", "Svr.Semantics.ABI"),
    "Svr/Logic/MutRef": ("Svr.Logic.MutRef", "Svr.Logic.Program", "Svr.Spec.ReturnedView",
                         "Svr.Logic.Typing.Ownership", "LifetimeLogic.Noel.Borrow"),
    "Svr/VC": ("Svr.VC", "Svr.Logic", "Svr.Spec", "Svr.Link.Binding", "Svr.Link.Calls", "Alaya.Language.Audit"),
    "Checker": ("Alaya", "Svr"),
}
IMPORTS = re.compile(r"^\s*(?:(?:public|meta) )*import\s+(\S+)", re.M)
DECLARATIONS = re.compile(
    r"^[ \t]*(?:(?:public|private|protected|noncomputable|unsafe|partial|opaque) +)*"
    r"(?:namespace|def|abbrev|structure|inductive|class|theorem|lemma|axiom) +"
    r"(?:_root_\.)?([A-Za-z_]\w*)\b", re.M)
RUST_INPUTS = re.compile(r'(?:#\s*\[\s*path\s*=|include(?:_str|_bytes)?!\s*\()\s*"([^"]+)"')
LEAN_INPUTS = re.compile(r'\binclude_(?:str|bytes)\s+"([^"]+)"')
EXTERNAL = ("Lean", "Init", "Std")
FORBIDDEN = re.compile(r"(?:examples|experiments|validation|benchmarks|dev/xtask)/|"
                       r"tests/(?:lean|integration|fixtures|differential|regression)/|"
                       r"\b(?:svr-proof|laws-proof|tree-proof|compiler-probe|alaya-validation)\b")


def config(path):
    return tomllib.loads(path.read_text())


def check_inputs(source, text, pattern, owner):
    for rel in pattern.findall(text):
        location = (source.parent / rel).resolve()
        require(location.is_relative_to(owner) and location.is_file(), (source, location))


def lean():
    for folder, allowed in MODULES.items():
        root = ROOT / folder
        for source in [root.with_suffix(".lean"), *root.rglob("*.lean")]:
            if source.name == "Checker.lean":
                continue
            text = source.read_text()
            require(not re.search(r"^\s*(?:example\b|#(?:guard|eval|check)\b)", text, re.M), source)
            require(not re.search(r"\binclude_(?:str|bytes)\b", text) and not FORBIDDEN.search(text),
                    f"downstream data in {source}")
            # A leaf with its own dependency budget is checked below.
            # Keep heap-specific imports local to their rules and assertion interpretation.
            leaf = source.relative_to(ROOT).with_suffix("").as_posix()
            imports = MODULES.get(leaf, allowed) if folder == "Svr/Logic/Program" else allowed
            for name in IMPORTS.findall(text):
                if folder == "Alaya":
                    if source == root / "BI.lean" or root / "BI" in source.parents:
                        continue  # Checked separately by the optional BI import boundary above.
                    require(not name.startswith("Alaya.BI"), f"BI leaked into {source}")
                if folder == "LifetimeLogic" and source != root / "Noel.lean" and root / "Noel" not in source.parents:
                    require(not name.startswith(("Noel", "LifetimeLogic.Noel")),
                            f"optional Noel-dependency leaked into {source}")
                require(any(name == m or name.startswith(m + ".") for m in imports + EXTERNAL),
                        (source, name))
    root = config(ROOT / "lakefile.toml")
    libs = {"Alaya", "LifetimeLogic", "Svr"}
    require({target["name"] for target in root["lean_lib"]} == libs, root["lean_lib"])
    require(root["lean_exe"] == [{"name": "alaya-proof", "root": "Checker.Main",
                                 "supportInterpreter": True}], root["lean_exe"])
    require(all(t.keys() == {"name"} for t in root["lean_lib"]), "unexpected library roots or inputs")
    require(set(root["defaultTargets"]) <= libs | {"Alaya.Language", "Alaya.Language.Metatheory",
                                                    "alaya-proof"}, root["defaultTargets"])
    require(not {"input_file", "input_dir", "testDriver", "srcDir"}.intersection(root), root)
    require(all("git" in dep and "path" not in dep for dep in root["require"]), root["require"])
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    require(all(p["type"] == "git" for p in manifest["packages"]), "local Lean dependency")
    for name in ("examples", "benchmarks", "tests"):
        base = ROOT / name
        # Importing a tool or a library should never put new client declarations
        # in that library's namespace. Include the standalone proof entry points.
        reserved = set(libs)
        if name != "examples":
            reserved.add("Laws")
        for directory, children, files in os.walk(base):
            children[:] = [d for d in children if d not in ("target", ".lake", ".git")]
            for file in files:
                if file.endswith(".lean"):
                    source = Path(directory) / file
                    foreign = reserved.intersection(DECLARATIONS.findall(source.read_text()))
                    require(not foreign, (source, "declarations in a dependency", foreign))
        for path in base.rglob("lakefile.toml"):
            if {"target", ".lake"}.intersection(path.parts):
                continue
            cfg = config(path)
            for dep in cfg.get("require", []):
                if "path" not in dep:
                    continue
                package = (path.parent / dep["path"]).resolve()
                allowed = {ROOT, path.parent}
                if name == "tests":
                    allowed.update((ROOT / "examples/laws", ROOT / "benchmarks"))
                require(package in allowed, (path, dep))
            for target in cfg.get("lean_lib", []) + cfg.get("lean_exe", []):
                src = (path.parent / target.get("srcDir", ".")).resolve()
                require(src.is_relative_to(path.parent), (path, target))
            for input_ in cfg.get("input_file", []) + cfg.get("input_dir", []):
                location = (path.parent / input_["path"]).resolve()
                if name != "tests":
                    require(location.is_relative_to(path.parent), (path, input_))
                require("target" in location.parts or location.exists(), (path, input_))


def rust():
    meta = json.loads(subprocess.check_output(
        ["cargo", "metadata", "--format-version=1", "--locked", "--all-features"], cwd=ROOT))
    local = {p["id"]: p for p in meta["packages"] if p["source"] is None}
    require(local.keys() == set(meta["workspace_members"]), "non-member path in tool dependency graph")
    require({p["name"] for p in local.values()} == CRATES.keys(), list(local))
    for node in meta["resolve"]["nodes"]:
        if node["id"] not in local:
            continue
        package = local[node["id"]]
        name = package["name"]
        folder = ROOT / "crates" / name
        require(Path(package["manifest_path"]) == folder / "Cargo.toml", folder)
        edges = {local[dep]["name"] for dep in node["dependencies"] if dep in local}
        require(edges <= CRATES[name], (name, edges - CRATES[name]))
        for dep in package["dependencies"]:
            if "path" in dep:
                require(dep["name"] in CRATES[name] and
                        Path(dep["path"]) == ROOT / "crates" / dep["name"], (name, dep))
        for target in package["targets"]:
            src = Path(target["src_path"])
            require("example" not in target["kind"] and src.is_relative_to(ROOT / "crates"), src)
        for source in [folder / "Cargo.toml", *folder.rglob("*.rs")]:
            if "target" in source.parts:
                continue
            text = source.read_text()
            require(not FORBIDDEN.search(text), f"downstream dependency in {source}")
            if not source.is_relative_to(folder / "src"):
                continue
            require(not re.search(r"^\s*#\s*\[\s*test\s*\]", text, re.M), source)
            require(not re.search(r"^\s*//[/!]\s*(?:#\s*)?(?:pub\s+)?fn\s+\w+\(", text, re.M), source)
            if name != "svr-rustc":
                require(not re.search(r"\bextern crate rustc_|\buse rustc_", text), source)
            check_inputs(source, text, RUST_INPUTS, folder)
    aliases = config(ROOT / ".cargo/config.toml")["alias"]
    require(shlex.split(aliases["alaya"]) == ["run", "--quiet", "--locked", "-p", "cargo-alaya", "--"],
            aliases)
    require("dev/xtask/Cargo.toml" in aliases["xtask"], aliases)


def example_sources(base):
    """Check direct loads and aliases, including those of virtual workspaces."""
    for directory, children, files in os.walk(base):
        children[:] = [d for d in children if d not in ("target", ".lake", ".git")]
        folder = Path(directory)
        for name in files:
            path = folder / name
            if path.suffix in (".rs", ".lean"):
                require(path.resolve().is_relative_to(base), path)
                inputs = RUST_INPUTS if path.suffix == ".rs" else LEAN_INPUTS
                check_inputs(path, path.read_text(), inputs, base)
            if folder.name != ".cargo" or name not in ("config", "config.toml"):
                continue
            alias = config(path).get("alias", {}).get("alaya")
            if alias is None:
                continue
            args = shlex.split(alias) if isinstance(alias, str) else alias
            require(args[:4] == ["run", "--quiet", "--locked", "--manifest-path"] and
                    args[5:] == ["--"] and
                    (folder.parent / args[4]).resolve() == ROOT / "crates/cargo-alaya/Cargo.toml", path)


def examples():
    example_sources(ROOT / "examples")
    for root, members in packages().items():
        for package in members:
            folder = Path(package["manifest_path"]).parent
            for dep in package["dependencies"]:
                if "path" in dep:
                    path = Path(dep["path"])
                    require(path == ROOT / "crates/alaya" or path.is_relative_to(ROOT / "examples"),
                            (folder, dep))
            logic = package["metadata"].get("alaya", {}).get("logic", {}) if package["metadata"] else {}
            if "checker" in logic or "lake" in logic:
                host = (folder / logic.get("lake", ".")).resolve()
                require(host.is_relative_to(root), (folder, host))
                executables = config(host / "lakefile.toml")["lean_exe"]
                [exe] = [e for e in executables if e["name"] == logic["checker"]]
                entry = host / exe.get("srcDir", ".") / (exe["root"].replace(".", "/") + ".lean")
                require(re.search(r"\bSvr\.Verify\.(?:library|libraries)\b", entry.read_text()), entry)
            for target in package["targets"]:
                require(Path(target["src_path"]).is_relative_to(folder), target["src_path"])


if __name__ == "__main__":
    lean()
    rust()
    examples()
    print("Checked Lean targets and imports, Cargo edges, source inputs, checker hosts and aliases.")
