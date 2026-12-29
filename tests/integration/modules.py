"""A project-owned Lean interpretation and a second Cargo package."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import tempfile

from tests.support.replay import ROOT, require, run

PROJECT = ROOT / "examples/search-tree"
DRIVER = ROOT / "target/debug/cargo-alaya"


def main():
    # The consumer is a separate Cargo root. Only this build supplies its inputs.
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        work = Path(tmp)
        # Keep the test independent of a previous checkout's published interfaces.
        args = [DRIVER, "build", "--workspace", "--no-search", "--frozen",
                "--lib", "--message-format=json", "--target-dir", str(work)]
        output = subprocess.check_output(args, cwd=PROJECT, text=True)
        events = list(map(json.loads, output.splitlines()))
        files = [Path(e["filename"]) for e in events if e["reason"] == "alaya-artifact"]
        published = {f.stem: json.loads(f.read_text()) for f in files}
        require(published.keys() == {"order", "keys", "client", "lib"}, files)
        linked = published["client"]
        provider, client = linked["modules"]
        require([provider] == published["order"]["modules"], "stale or missing dependency")
        require(client["imports"] == ["order"], "lost direct import")
        require(all(m["evidence"] is None for m in linked["modules"]), "unexpected solver evidence")

        def reject(archive, reason, *, plan=False, program=False):
            path = work / "bad.json"
            path.write_text(json.dumps(archive))
            action = "check-program" if program else ("plan-archive" if plan else "check-archive")
            run("lake", "env", ".lake/build/bin/tree-proof", action, path,
                cwd=PROJECT, reject=reason)

        # A valid conclusion cannot excuse a broken implementation in a dependency.
        broken = deepcopy(linked)
        source = broken["modules"][0]["program"]["programs"]
        source[0][2] = source[-1][2]
        reject(broken, "order::singleton")

        # An interface cannot invent theorems or change their interpretation.
        forged = deepcopy(linked)
        forged["modules"][0]["interface"]["laws"][0]["requires"] = []
        reject(forged, "incompatible declaration", plan=True)
        forged = deepcopy(linked)
        forged["modules"][0]["interface"]["profile"] = "another interpretation"
        reject(forged, "incompatible interpretation", plan=True)

        # Both header and implementation agree that the theorem is private.
        # Even a client that knows its exact ID must lose access.
        private = deepcopy(linked)
        entry = private["modules"][0]
        entry["program"]["exports"].remove("order::insert_ordered")
        api = entry["interface"]
        api["laws"] = [law for law in api["laws"] if law["id"] != "order::insert_ordered"]
        reject(private, "order::insert_ordered", plan=True)
        forward = deepcopy(linked)
        forward["modules"].reverse()
        reject(forward, "missing or forward import", plan=True)

        # The executable rescaling needs the actual bounds lemma. Removing
        # the call must lose the proof even though the contract is unchanged.
        executable = published["lib"]
        require(executable["libraries"] == [["search_tree::keys", published["keys"]]],
                "program did not use this build's proof")
        unassisted = deepcopy(executable)
        unassisted["functions"][0]["using"] = []
        unassisted["libraries"] = []
        reject(unassisted, "contract verification failed for tree_client::scale_key", program=True)
        tampered = deepcopy(executable)
        tampered["libraries"][0][1]["modules"][0]["interface"]["laws"][-1]["requires"] = []
        reject(tampered, "incompatible declaration", program=True)
    print("Verified ordered insertion, key scaling and rejection of forged proof archives")


if __name__ == "__main__":
    main()
