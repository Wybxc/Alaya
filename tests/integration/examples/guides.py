"""Check runnable Rust from the guides in a new, ordinary Cargo workspace.

Partial proof bodies are excerpts of checked targets. Low-level library
implementations and the standalone certificate producer have Rust tests.
"""
import json
from pathlib import Path
import re
import subprocess
import tempfile

from tests.integration.examples.verify import ROOT, check, packages


def rust(path):
    return re.findall(r"^```rust\n(.*?)^```$", (ROOT / path).read_text(), re.M | re.S)


def excerpt(body, path):
    if " ".join(body.split()) not in " ".join((ROOT / path).read_text().split()):
        raise ValueError(f"guide excerpt diverges from {path}: {body.splitlines()[0]}")


def sources(root):
    def library(name, *parts, deps="alaya.workspace = true"):
        folder = root / "packages" / name
        (folder / "src").mkdir(parents=True)
        (folder / "Cargo.toml").write_text(
            f'[package]\nname = "{name}"\nversion = "0.1.0"\nedition = "2024"\n'
            f'[dependencies]\n{deps}\n')
        (folder / "src/lib.rs").write_text("\n".join(parts))

    for index, body in enumerate(rust("README.md")):
        library(f"intro{index}", body, deps="alaya.workspace = true" if "alaya::" in body else "")

    # The guide introduces the pieces of a library before its caller.
    plain, cut, maximum, three, peak, within, scale, scaled, span, inc = rust("docs/programs/pure.md")
    library("plain", plain, deps="")
    library("pure", cut, maximum, three, inc)
    library("consumer", peak, deps='alaya.workspace = true\npure = { path = "../pure" }')
    library("scaled", scaled)
    excerpt(within, "examples/search-tree/src/lib.rs")
    excerpt(scale, "examples/search-tree/client/src/lib.rs")
    [reverse] = rust("docs/programs/predicates.md")
    excerpt(reverse, "examples/proof-mode/examples/reverse.rs")

    ordered, _, _, counter, _, select = rust("docs/programs/models.md")
    library("ordered", ordered, span)
    library("counter", counter)
    library("field", *rust("docs/programs/borrowing.md"))
    excerpt(select, "examples/contracts/src/selectors.rs")

    map_frame, finish, call, transfer = rust("docs/proof-mode.md")
    library("spatial", map_frame, "#[alaya::module] pub mod loans {", finish, "}",
            deps='alaya.workspace = true\n[package.metadata.alaya.logic]\nprofile = "bi"')
    library("framed-call", call)
    excerpt(transfer, "examples/proof-mode/examples/transfer.rs")

    parity, _ = rust("docs/rust.md")
    chain, bounds, local, typing, replace, calculation, use = rust("docs/language.md")
    library("proofs", chain, bounds, parity, "#[alaya::module] pub mod derived {",
            local, replace, "}")
    excerpt(typing, "examples/laws/src/transport.rs")
    excerpt(calculation, "examples/laws/src/smart_add.rs")
    excerpt(use, "examples/proofs/src/steps.rs")
    (variable,) = rust("docs/programs/substitution.md")
    excerpt(variable, "examples/laws/src/substitution_law.rs")


def main():
    target = ROOT / "target"
    target.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=target, prefix="guides-") as directory:
        root = Path(directory)
        print("Checking Rust guides with the standard and bi profiles and search disabled", flush=True)
        alaya = json.dumps(str(ROOT / "crates/alaya"))
        (root / "Cargo.toml").write_text(
            '[workspace]\nresolver = "3"\nmembers = ["packages/*"]\n'
            f'[workspace.dependencies]\nalaya = {{ path = {alaya} }}\n')
        sources(root)
        subprocess.run(["cargo", "generate-lockfile", "--offline", "--manifest-path",
                        root / "Cargo.toml"], cwd=ROOT, check=True)
        check(root, packages(root)[root], all_features=True, no_search=True)


if __name__ == "__main__":
    main()
