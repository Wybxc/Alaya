"""Give an isolated test the joint local workspace and its locked dependencies."""
import os
from pathlib import Path
import shutil

WORKSPACE = Path(__file__).resolve().parents[2]


def stage(root):
    for name in ("Cargo.toml", "Cargo.lock", "rust-toolchain.toml"):
        shutil.copyfile(WORKSPACE / name, root / name)
    for path in ("crates", "examples", "validation/driver", "validation/producers",
                 "validation/programs", "validation/tools", "validation/tests"):
        shutil.copytree(WORKSPACE / path, root / path, copy_function=shutil.copyfile,
                        ignore=shutil.ignore_patterns(".lake", "target"))
    (root / "validation").mkdir(exist_ok=True)
    return root / "validation"


def rust_env(**extra):
    # Lake supplies a separate LLVM for Lean. rustc must load its own version.
    env = dict(os.environ, **extra)
    for key in ("LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH"):
        env.pop(key, None)
    return env
