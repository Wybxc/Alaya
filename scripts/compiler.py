"""Check SVR's concrete bindings with a pinned rustc, independently of syn and Lean."""
import difflib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "out/compiler"
DATE = "nightly-2026-12-17"
COMMIT = "09a4ad6b65feb4e363c5625faf96a1e53db026b5"
EXPR = "svr_runtime::simplifier::Expr"
# These source types come from the Rust side of the verified interpretations.
# A common shape alone cannot distinguish the two signed machine widths.
TYPES = {"integer": "i64", "index": "usize", "word": "i32", "tree": EXPR,
         "boxed": f"Box<{EXPR}>", "pair": "(i32,i32)", "field_loan": "&mut i32",
         "pair_loan": "&mut (i32,i32)"}
SIG = {"value": "i32,i32->i32", "fieldOf": "&mut (i32,i32)->&mut i32"}


def toolchain():
    for name in (os.environ.get("SVR_NIGHTLY", DATE), "nightly"):
        p = subprocess.run(["rustup", "run", name, "rustc", "-vV"], capture_output=True, text=True)
        if not p.returncode and f"commit-hash: {COMMIT}" in p.stdout.splitlines():
            return name
    raise SystemExit(f"need rustc {COMMIT}. Install with rustup toolchain install {DATE} "
                     "--profile minimal --component rustc-dev,llvm-tools")


def sort_name(shape):
    if isinstance(shape, str):
        return "svr_spec::math::" + {"expr": "Expr", "int": "Int", "nat": "Nat"}[shape]
    if set(shape) == {"loan"}:
        return f"svr_spec::math::Loan<{sort_name(shape['loan']['value'])}>"
    if set(shape) != {"pair"}:
        raise ValueError(f"unsupported model shape {shape}")
    pair = shape["pair"]
    return f"({sort_name(pair['left'])},{sort_name(pair['right'])})"


def expected(models, selectors):
    rows = []
    for field, ty in TYPES.items():
        head, *tail = field.split("_")
        key = head + "".join(s.title() for s in tail)
        rows.append(("model", field, ty, sort_name(models[key]["model"])))
    if len(models) != len(TYPES):
        raise ValueError("extra requests in the model registry")
    for method in selectors.values():
        owner, name = method["ensures"]["id"].split(".")
        if owner != method["traitId"].split("::")[-1]:
            raise ValueError("inconsistent trait name")
        rows.append(("call", method["traitId"], method["implId"], name,
                     SIG[method["footprint"]], method["target"]))
    return sorted(rows)


def check(rows, report):
    seen, targets = [], {}
    for line in report.read_text().splitlines():
        parts = line.split("\t")
        if parts[0] == "call":
            actual = parts.pop()
            public = parts[-1]
            if targets.setdefault(public, actual) != actual:
                raise ValueError(f"conflicting definitions for {public}")
        seen.append(tuple(parts))
    if sorted(seen) != rows:
        diff = difflib.unified_diff([" ".join(r) for r in rows], [" ".join(r) for r in sorted(seen)],
                                    "verified inputs", "rustc", lineterm="")
        raise ValueError("binding mismatch\n" + "\n".join(diff))
    return targets


def inspect(channel, root, work, label, features=()):
    report = work / f"{label}.tsv"
    env = dict(os.environ, RUSTC_WORKSPACE_WRAPPER=str(OUT / "inspect"), SVR_REPORT=str(report))
    # A unique output path forces the wrapper to run even when Cargo would reuse
    # the last build. The dependencies remain cached between runs.
    subprocess.run(["cargo", f"+{channel}", "rustc", "--locked", "-q", "--lib", "-p", "svr-spec",
                    "--target-dir", OUT / "target", *features, "--", "-Zmir-opt-level=0",
                    f"--emit=metadata={work / (label + '.rmeta')}"], env=env, cwd=root, check=True)
    return report


def inputs(channel, root, key, features=()):
    raw = subprocess.check_output(["cargo", f"+{channel}", "run", "--locked", "-q", "-p",
                                   "svr-spec", "--target-dir", OUT / "target", *features, "--", key],
                                  cwd=root)
    data = json.loads(raw)
    if data != json.loads((ROOT / "fixtures" / f"{key}.json").read_text()):
        raise ValueError(f"{key} differs from the input checked by Lean")
    return data


def swapped_widths(channel, work, rows):
    """Type-correct mutation that survives both Rust's type checker and the erased JSON."""
    root = work / "svr"
    root.mkdir()
    for name in ("Cargo.toml", "Cargo.lock", "rust-toolchain.toml"):
        shutil.copyfile(ROOT / name, root / name)
    shutil.copytree(ROOT / "crates", root / "crates")
    lib = root / "crates/spec/src/lib.rs"
    text = lib.read_text().replace("integer: Declaration<i64>", "integer: Declaration<i32>")
    lib.write_text(text.replace("word: Declaration<i32>", "word: Declaration<i64>"))
    inputs(channel, root, "models")
    report = inspect(channel, root, work, "swapped")
    widths = {"integer": "i32", "word": "i64"}
    mutated = [(kind, field, widths.get(field, ty), *tail) if kind == "model"
                else (kind, field, ty, *tail) for kind, field, ty, *tail in rows]
    check(mutated, report)
    try:
        check(rows, report)
    except ValueError:
        print("Rejected swapped i32/i64 inputs with identical mathematical models.")
        return
    raise ValueError("accepted the wrong Rust input widths")


def main():
    channel = toolchain()
    OUT.mkdir(parents=True, exist_ok=True)
    rustc = ["rustc", f"+{channel}"]
    lib = Path(subprocess.check_output([*rustc, "--print", "sysroot"], text=True).strip()) / "lib"
    subprocess.run([*rustc, "--edition", "2024", "-Dwarnings", "-L", lib, "-C", "rpath",
                    ROOT / "compiler/driver.rs", "-o", OUT / "inspect"], check=True)
    with tempfile.TemporaryDirectory(dir=OUT) as temp:
        work = Path(temp)
        actual = {}
        for mode, features in (("safe", []), ("raw", ["--features", "svr-borrow/raw"])):
            rows = expected(inputs(channel, ROOT, "models", features),
                            inputs(channel, ROOT, "selectors", features))
            report = inspect(channel, ROOT, work, mode, features)
            actual[mode] = check(rows, report)
            print(f"{mode} resolved {len(rows)} bindings, including {actual[mode]['svr_borrow::larger_mut']}")
        changed = {k for k, v in actual["safe"].items() if actual["raw"][k] != v}
        if changed != {"svr_borrow::larger_mut"}:
            raise ValueError(f"unexpected provider change {changed}")
        swapped_widths(channel, work, rows)
        for mode in actual:
            shutil.copyfile(work / f"{mode}.tsv", OUT / f"{mode}.tsv")


if __name__ == "__main__":
    main()
