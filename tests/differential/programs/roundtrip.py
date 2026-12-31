"""Compose a recursive Rust contract with a theorem from another package."""
from pathlib import Path
import shutil
import tempfile

from tests.differential.programs.spatial_calls import package, verify
from tests.support.replay import ROOT, run


def check(root):
    (root / "Cargo.toml").write_text(
        '[workspace]\nresolver="3"\nmembers=["arena","laws","consumer"]\n')
    examples = ROOT / "examples"
    arena = (examples / "proof-mode/examples/reverse.rs").read_text()
    chain = (examples / "proof-mode/src/chain.rs").read_text()
    provider = arena.split("fn main()")[0].replace('include!("../src/chain.rs");', chain)
    owned = (examples / "proof-mode/examples/owned.rs").read_text().split("fn main()")[0]
    package(root, "arena", provider + "\npub mod owned;\n")
    (root / "arena/src/owned.rs").write_text(owned.replace('include!("../src/chain.rs");', "use crate::chain;"))
    package(root, "laws", (examples / "proofs/src/structural.rs").read_text())
    package(root, "consumer", Path(__file__).with_suffix(".rs").read_text(),
            'arena = { path="../arena" }\nlaws = { path="../laws" }')
    with (root / "consumer/Cargo.toml").open("a") as manifest:
        manifest.write('imports.chain = { crate="arena" }\n'
                       'imports.structural = { crate="laws" }\n')
    verify(root, "consumer")
    replay = root / "Roundtrip.lean"
    shutil.copyfile(Path(__file__).with_name(replay.name), replay)
    run("lean", "-R", root, replay)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        check(Path(tmp))
    print("Checked double reversal on a slice and a generic owned chain using independent list laws.")
