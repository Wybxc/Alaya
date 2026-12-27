"""Test public program verification in an unrelated, unregistered Cargo project."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from replay import ROOT, require


def replay_contracts(root, data, index):
    entry = root / "Replay.lean"
    entry.write_text("""import Alaya.Program.Check
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
#alaya_program "program.json"
#check checked.«downstream::maximum».valid
#check checked.«downstream::three».implements
example : ((checked.«downstream::three».run (fun | 0 => -8 | 1 => 12 | _ => 3)).map
    (fun out => out 0)) = some 12 := by rfl
""")
    def replay(reject=None):
        (root / "program.json").write_text(json.dumps(data))
        p = subprocess.run(["lake", "env", "lean", str(entry)], cwd=ROOT,
                           capture_output=True, text=True, timeout=180)
        msg = p.stdout + p.stderr
        if reject:
            require(p.returncode and reject in msg, msg[-1000:])
        else:
            require(p.returncode == 0 and "three».implements" in msg, msg[-1000:])

    replay()
    # Keep the promised predicate intact and replace only the implementation.
    f = data["functions"][index]
    f["body"] = ["assign", 2, [["slot", 0]], ["return"]]
    replay("contract verification failed for downstream::maximum")
    f["body"] = ["call", index, [["slot", 0], ["slot", 1]], 2, ["return"]]
    replay("unknown, recursive or forward call")
    f["requires"] = [["slot", 2]]
    replay("invalid operand")


def exercise(root):
    # Use the actual Cargo plugin lookup. A user project needs no Lake files.
    out = ROOT / "target/pure-controls"
    env = dict(os.environ, PATH=str(ROOT / "target/debug") + os.pathsep + os.environ["PATH"],
               CARGO_TARGET_DIR=str(out), CARGO_NET_OFFLINE="true")
    for key in ("DYLD_LIBRARY_PATH", "LD_LIBRARY_PATH"):
        env.pop(key, None)
    (root / "src").mkdir()
    (root / "Cargo.toml").write_text(f"""[workspace]
[package]
name = "downstream"
version = "0.0.0"
edition = "2024"
[dependencies]
alaya = {{path = {json.dumps(str(ROOT / 'crates/alaya'))}}}
""")
    for name in ("Cargo.lock", "rust-toolchain.toml"):
        shutil.copyfile(ROOT / name, root / name)
    source = root / "src/lib.rs"

    def check(text, *args, reject=None):
        source.write_text(text)
        proc = subprocess.run(["cargo", "alaya", *args], cwd=root, env=env,
                              capture_output=True, text=True, timeout=300)
        expected = 101 if reject else 0
        if proc.returncode != expected or (reject and reject not in proc.stderr):
            raise AssertionError((args, proc.returncode, reject, proc.stderr[-1400:]))
        if reject:
            print("Rejected", reject, flush=True)
        return proc

    sample = (ROOT / "examples/pure/src/lib.rs").read_text()
    maximum = sample.split("#[spec]", 2)
    single = maximum[0] + "#[spec]" + maximum[1]
    result = check(single)
    require("Verified contract of downstream::maximum" in result.stderr, result.stderr)
    incorrect = single.replace("else { b }", "else { a }")
    check(incorrect, reject="contract verification failed for downstream::maximum")

    # In release mode rustc can omit overflow checks. The checked IR must
    # still prove every intermediate fits the machine type.
    check(sample, "build", "--release", "--deny-unverified", "--locked")
    path = out / "alaya/contracts/downstream/lib.json"
    published = path.read_bytes()
    data = json.loads(published)
    names = [f["name"].split("::")[-1] for f in data["functions"]]
    require(len(names) == 6 and set(names) ==
            {"maximum", "three", "step", "sorted", "choose", "one_sided"}, names)
    require(names.index("maximum") < names.index("three"), names)
    replay_contracts(root, data, names.index("maximum"))
    bad = """use alaya::spec;
#[spec] #[ensures(result == n)]
pub fn overflow(n: u8) -> u8 { let _ignored = n + 1; n }
"""
    check(bad, "build", "--release", reject="contract verification failed for downstream::overflow")
    require(path.read_bytes() == published, "failed build replaced an interface")

    # Calls are modular, even for a trivial implementation and an ignored result.
    check("""use alaya::spec;
#[spec] #[requires(n < 10)] #[ensures(result == n)]
fn limited(n: u8) -> u8 { n }
#[spec] #[ensures(result == n)]
pub fn caller(n: u8) -> u8 { let _ = limited(n); n }
""", reject="contract verification failed for downstream::caller")
    proc = check("""use alaya::spec;
#[spec] #[ensures(result >= n)]
fn lower_bound(n: i16) -> i16 { n }
#[spec] #[ensures(result == n)]
pub fn needs_equality(n: i16) -> i16 { lower_bound(n) }
""", "--message-format=json", reject="contract verification failed for downstream::needs_equality")
    events = list(map(json.loads, proc.stdout.splitlines()))
    require([e for e in events if e["reason"] == "build-finished"] ==
            [{"reason": "build-finished", "success": False}], events[-2:])
    errors = [e["message"] for e in events if e["reason"] == "compiler-message"
              and "needs_equality" in e["message"]["message"]]
    require(len(errors) == 1 and len(errors[0]["spans"]) == 1, events[-2:])
    site = errors[0]["spans"][0]
    require(site["is_primary"] and Path(site["file_name"]).samefile(source) and
            source.read_bytes()[site["byte_start"]:site["byte_end"]] == b"needs_equality", site)

    for body, reason in [
        ("fn cycle(x:i32)->i32 { if x == 0 { 0 } else { cycle(x-1) } }", "recursive calls"),
        ("fn spin(x:i32)->i32 { let mut n=x; while n<0 {n+=1;} n }", "loops are not supported"),
        ("fn read(x:&i32)->i32 { *x }", "unsupported type"),
        ("#[requires(result == 0)] fn wrong(x:i32)->i32 { x }", "not available in a precondition"),
    ]:
        check("#[alaya::spec] #[ensures(result == 0)] " + body, reject=reason)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="alaya-programs-") as folder:
        exercise(Path(folder))
    print("Verified pure Rust contracts, modular calls and rejecting cases")
