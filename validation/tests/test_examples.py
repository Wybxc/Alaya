"""Exercise example discovery on a fresh Cargo workspace with no registered names."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from validation.scripts import examples


class ExampleDiscovery(unittest.TestCase):
    def setUp(self):
        target = examples.ROOT / "target"
        target.mkdir(exist_ok=True)
        scratch = tempfile.TemporaryDirectory(dir=target, prefix="discovery-")
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name) / "examples"
        self.workspace = self.root / "bundle"
        # This child sorts before the workspace's own Cargo.toml.
        self.library = self.package(self.workspace, "standalone", 'members = ["00-client"]')
        self.package(self.workspace / "00-client", "independent")
        self.lock(self.workspace)

    @staticmethod
    def package(folder, name, members=None):
        (folder / "src").mkdir(parents=True)
        data = f'[package]\nname = "{name}"\nversion = "0.1.0"\nedition = "2024"\n'
        if members:
            data += f"[workspace]\n{members}\n"
        (folder / "Cargo.toml").write_text(data)
        source = folder / "src/lib.rs"
        source.write_text("pub fn next(x: u8) -> u8 { if x < 255 { x+1 } else { x } }")
        return source

    @staticmethod
    def lock(folder):
        subprocess.run(["cargo", "generate-lockfile", "--offline",
                        "--manifest-path", folder / "Cargo.toml"], check=True)

    def discover(self):
        with patch.object(examples, "EXAMPLES", self.root):
            return examples.packages()

    def test_workspace_root_and_members(self):
        virtual = self.root / "virtual"
        self.package(virtual / "nested", "third")
        (virtual / "Cargo.toml").write_text('[workspace]\nresolver = "3"\nmembers = ["nested"]\n')
        self.lock(virtual)
        groups = self.discover()
        self.assertEqual(set(groups), {self.workspace, virtual})
        self.assertCountEqual([p["name"] for p in groups[self.workspace]],
                              ["standalone", "independent"])
        self.assertEqual([p["name"] for p in groups[virtual]], ["third"])

    def test_strict_coverage(self):
        packages = self.discover()[self.workspace]
        with redirect_stdout(StringIO()):
            examples.check(self.workspace, packages, True)
        for body, reason in [
            ("", "incomplete verification"),
            ("pub fn unfinished() { loop {} }", "Unsupported"),
            ("pub fn broken() { assert!(false); }", "Unproved"),
        ]:
            with self.subTest(reason=reason), redirect_stdout(StringIO()):
                self.library.write_text(body)
                with self.assertRaisesRegex(RuntimeError, reason):
                    examples.check(self.workspace, packages, True)
