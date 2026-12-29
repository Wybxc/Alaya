"""Build three real Cargo snapshots, record search calls and independently link all proofs."""
import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from tests.support.staging import rust_env, stage as stage_workspace

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT.parent / "target/cross"
FIXTURES = ROOT / "integration/limits/variants"
LINK = ROOT / ".lake/build/bin/svr-link"
SNAPSHOTS = ("initial", "private", "contract")


def require(test, message):
    if not test:
        raise AssertionError(message)


def json_file(p):
    return json.loads(p.read_text())


def put(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(value if isinstance(value, str) else json.dumps(value, indent=2) + "\n")
    return path


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def edit(path, old, new):
    text = path.read_text()
    require(text.count(old) == 1, f"mutation site is no longer unique in {path}")
    put(path, text.replace(old, new))


def run(*cmd, cwd=ROOT, env=None, reject=None, save=None):
    p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=600)
    if "PANIC at" in p.stdout + p.stderr:
        raise RuntimeError(f"Lean panicked while running {cmd}")
    if save is not None:
        put(save, p.stdout)
    if reject is not None:
        d = json.loads(p.stdout)
        require(p.returncode == 1 and d["ok"] is False and reject in d["diagnostic"],
                (cmd, p.returncode, reject, d))
        print("rejected", d["diagnostic"], flush=True)
        return d["diagnostic"]
    if p.returncode != 0:
        raise RuntimeError((cmd, p.returncode, p.stdout[-1500:], p.stderr[-1500:]))
    return p.stdout


def artifact_env(public, *more):
    roots = [str(public), *map(str, more), os.environ["LEAN_PATH"]]
    return dict(os.environ, LEAN_PATH=os.pathsep.join(roots))


def cache_step(directory, cache, role, binary, header, program):
    jobs = directory / (role + ".jobs.json")
    answer = program.parent / "evidence.json"
    report = directory / (role + ".activity.json")
    run(LINK, role, header, program, save=jobs)
    run(binary, "cached", jobs, cache / (role + ".json"), report, save=answer)
    activity = json_file(report)
    all_jobs = [j for plan in json_file(jobs)["plans"] for j in plan["jobs"]]
    expected = [j["claim"]["name"] for j in all_jobs if "assigned" not in j]
    require(sorted(activity["searched"] + activity["reused"]) == sorted(expected),
            "incomplete solver accounting")
    answers = dict(json_file(answer)["answers"])
    require(len(answers) == len(all_jobs), "missing evidence")
    for job in all_jobs:
        if "assigned" in job:
            require(answers[job["claim"]["name"]] == job["assigned"], "authored proof replaced")
    return activity


def client_modules(repo, env, destination):
    """Keep both proof modules in their real Cargo targets. The lowerer
    receives the active module text and the public API as data."""
    inspect = ROOT.parent / "target/debug/cargo-alaya"
    result = json.loads(run(inspect, "inspect", "--manifest-path", "../examples/limits/Cargo.toml",
                            "--offline", "--locked", "-p", "limit-client",
                            "--features", "proofs", "--lib", "--example", "direct", cwd=repo, env=env))
    selected = {}
    for target in result["targets"]:
        [book] = target["books"]
        require(book["module"] == "consumer_laws" and not book["definitions"], book["item"])
        [kind] = target["target"]["kind"]
        require(kind not in selected, ("duplicate Cargo target", kind))
        selected[kind] = book["text"]
    require(set(selected) == {"lib", "example"}, selected.keys())
    for kind, text in selected.items():
        put(destination / f"{kind}.rs", text)


def direct_client(out, header, client, isolated):
    # Lower the proof-only example with only the basis and API
    # in scope. The public link, including both mathematical signatures,
    # is determined by the verifier again below.
    folder = out / "integration/limits/proofs/direct"
    program = folder / "program.json"
    run(client, "lower", "profile.json", "api.json", "example.rs", cwd=isolated, save=program)
    jobs = json.loads(run(LINK, "client", header, program, save=out / "direct.jobs.json"))["plans"]
    ordinary = json_file(out / "client.jobs.json")["plans"]
    require(len(jobs) == len(ordinary) == 2 and all(
        new["claim"]["target"] == old["claim"]["target"] for old, new in zip(ordinary, jobs)),
        "client statements changed")
    require(all("assigned" in job for plan in jobs for job in plan["jobs"]),
            "unfilled obligation in the explicit client")
    text = json.loads(run(LINK, "client-source", header, program))
    put(folder / "proof.rs", text)


def verify_direct(out, fresh, api, client):
    folder = out / "integration/limits/proofs/direct"
    args = [api, folder / "program.json", folder / "proof.rs", client / "consumer.rs", client / "lib.rs"]
    # The process has no solver on PATH. Its Lean path contains only
    # the framework and current public artifact, never the provider.
    with tempfile.TemporaryDirectory(prefix="verify-direct-", dir=out) as work:
        report = json.loads(run(LINK, "verify-closed", *args, env=dict(fresh, PATH=work),
                                cwd=work, save=out / "direct-replay.json"))
    require(report["ok"] and {"limits::maximum", "limits::through"}.issubset(
        report["theorems"][0]["dependencies"]), "explicit client did not use both exports")
    print("explicit client replayed without search", flush=True)


def build_rust(repo, out, cache):
    env = rust_env(CARGO_TARGET_DIR=str(OUT / "cargo"))
    cargo = ("--offline", "--locked")
    # The last change touches only the public proof API.
    if out.parent.name != "contract":
        run("cargo", "test", *cargo, "-p", "integration-tests", "--test", "limits", cwd=repo, env=env)
    run("cargo", "build", *cargo, "-p", "limit-tools", cwd=repo, env=env)
    provider = OUT / "cargo/debug/limits-export"
    client = OUT / "cargo/debug/limits-client"
    pub = out / "integration/limits/proofs/public"
    consumer = out / "integration/limits/proofs/client"
    pub.mkdir(parents=True, exist_ok=True)
    consumer.mkdir(parents=True, exist_ok=True)
    header, profile = pub / "api.json", OUT / "profile.json"
    run(provider, "export", profile, header, pub / "program.json", cwd=out)
    library_activity = cache_step(out, cache, "library", provider, header, pub / "program.json")
    # Only the client's own proof modules, profile and public header are available here.
    isolated = repo / "client-input"
    isolated.mkdir(exist_ok=True)
    shutil.copyfile(profile, isolated / "profile.json")
    shutil.copyfile(header, isolated / "api.json")
    client_modules(repo, env, isolated)
    run(client, "lower", "profile.json", "api.json", "lib.rs", cwd=isolated, save=consumer / "program.json")
    client_activity = cache_step(out, cache, "client", client, header, consumer / "program.json")
    direct_client(out, header, client, isolated)
    return {"library": library_activity, "client": client_activity}


def lean_module(name, root, emitted, env):
    target = emitted / (name + ".olean")
    folder = Path("integration/limits/proofs")
    src = root / folder / (name + ".lean")
    shutil.copyfile(ROOT / folder / src.name, src)
    lean = Path(os.environ["LEAN_SYSROOT"]) / "bin/lean"
    with tempfile.TemporaryDirectory(prefix="no-solver-", dir=root) as empty:
        # The Lean module checks its actual declarations with Alaya.Language.audit.
        run(lean, "-R", src.parent, "-o", target, src, cwd=root, env=dict(env, PATH=empty))


def stage_sources(repo, out):
    for crate, files in {"provider": ["lib.rs", "implementation.rs", "laws.rs"],
                         "client": ["lib.rs", "consumer.rs", "proofs.rs", "direct.rs"]}.items():
        for file in files:
            rel = Path("../examples/limits") / crate / "src" / file
            (out / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(repo / rel, out / rel)


def verify(out, stage, public, built):
    pub = out / "integration/limits/proofs/public"
    consumer = out / "integration/limits/proofs/client"
    client = out / "../examples/limits/client/src"
    api = pub / "api.json"
    proof = ["verify", api, consumer / "program.json", consumer / "evidence.json",
             client / "consumer.rs", client / "lib.rs"]
    env = artifact_env(built, public)
    # The native roots already call the same independent checkers used by
    # the CLI. Only the private change needs standalone replay, because it
    # must keep both compiled public artifacts intact.
    fresh = artifact_env(public)
    if stage == "private":
        fixed = [public / "LimitExports.olean", built / "LimitClient.olean"]
        before = [(digest(p), p.stat().st_mtime_ns) for p in fixed]
        run(LINK, "exports", api, pub / "program.json", pub / "evidence.json",
            env=env, save=out / "library-replay.json")
        report = json.loads(run(LINK, *proof, env=fresh, save=out / "client-replay.json"))
        require(report["ok"] and {"limits::maximum", "limits::through"}.issubset(
            report["theorems"][0]["dependencies"]), "client did not use both exports")
        verify_direct(out, fresh, api, client)
        require(before == [(digest(p), p.stat().st_mtime_ns) for p in fixed],
                "private change recompiled a public artifact")
    else:
        lean_module("LimitExports", out, public, fresh)
        lean_module("LimitClient", out, built, fresh)
    lean_module("LimitProvider", out, built, env)
    lean_module("LimitLink", out, built, env)
    return proof


def compare(old, new, rel, same=True):
    require((digest(old / rel) == digest(new / rel)) == same, f"unexpected change at {rel}")


def validate_history(history, refresh):
    old, private, changed = [OUT / s / "tests" for s in SNAPSHOTS]
    for name in ("../examples/limits/client/src/consumer.rs", "../examples/limits/client/src/proofs.rs",
                 "integration/limits/proofs/client/program.json"):
        if name.endswith("/proofs.rs"):
            require(digest(FIXTURES / "enclose/proofs.rs") == digest(old / name),
                    "wrong incremental search input")
        elif not refresh or name.startswith("../examples/"):
            compare(ROOT, old, name)
        compare(old, private, name)
        compare(private, changed, name)
    direct = "../examples/limits/client/src/direct.rs"
    for path in [direct, "integration/limits/proofs/direct/program.json", "integration/limits/proofs/direct/proof.rs"]:
        if not refresh or path.startswith("../examples/"):
            compare(ROOT, old, path)
        compare(old, private, path)
        compare(private, changed, path, False)
    compare(old, private, "../examples/limits/provider/src/laws.rs")
    compare(private, changed, "../examples/limits/provider/src/laws.rs", False)
    compare(old, private, "../examples/limits/provider/src/implementation.rs", False)
    compare(private, changed, "../examples/limits/provider/src/implementation.rs")
    for file in ("public/api", "public/evidence", "public/program", "client/evidence"):
        rel = f"integration/limits/proofs/{file}.json"
        if not refresh:
            compare(ROOT, old, rel)
        compare(old, private, rel)
        compare(private, changed, rel, False)
    for role in ("library", "client"):
        require(not history["initial"][role]["reused"], "expected cold search")
        require(not history["private"][role]["searched"], "private change leaked through API")
        require(history["contract"][role]["searched"] and history["contract"][role]["reused"],
                "public change must affect a strict subset")
    for role, law in [("library", "limits::maximum/"), ("client", "consumer_laws::three/")]:
        require(all(k.startswith(law) for k in history["contract"][role]["searched"]),
                "unrelated search")
    require(history["initial"]["client"]["solvers"].get("enclose", 0) > 0, "missing domain strategy")


def force_cache_hit(cache, out, old, role):
    # Keep *all* current keys and replace only the suggestions. Simulate
    # an untrusted cache that insists these old proofs are current.
    where, tool = {"library": ("public", "limits-export"),
                   "client": ("client", "limits-client")}[role]
    stored = json_file(cache / (role + ".json"))
    previous = old / "integration/limits/proofs" / where / "evidence.json"
    answers = json_file(previous)["answers"]
    require(stored and set(stored) <= set(dict(answers)), "missing old suggestions")
    for name, record in stored.items():
        record["suggestion"] = dict(answers)[name]
    corrupt = put(out / (role + ".forced-cache.json"), stored)
    forged = out / (role + ".forced-evidence.json")
    report = out / (role + ".forced-search.json")
    run(OUT / "cargo/debug" / tool, "cached", out / (role + ".jobs.json"), corrupt, report,
        save=forged)
    activity = json_file(report)
    require(not activity["searched"] and sorted(activity["reused"]) == sorted(stored),
            "stale-replay test did not force all cache hits")
    current = dict(json_file(forged)["answers"])
    require(all(current[name] == record["suggestion"] for name, record in stored.items()),
            "stale suggestions were not submitted")
    return forged


def logical_only(repo, public, proof):
    """Prove exactly the original relation, then require a runtime operand."""
    src = repo / "../examples/limits/client/src/proofs.rs"
    edit(src, "(top, (first_pair, last_pair))", """Exists::intro(
            Exists(|z: Int| cap(a, b, z) && cap(b, c, z)),
            top,
            And::intro(first_pair, last_pair)
        )""")
    cargo = rust_env(CARGO_TARGET_DIR=str(OUT / "cargo"))
    client = OUT / "cargo/debug/limits-client"
    directory = OUT / "logical-only"
    directory.mkdir(exist_ok=True)
    (directory / "api.json").write_bytes(proof[1].read_bytes())
    client_modules(repo, cargo, directory)
    program = directory / "program.json"
    evidence = directory / "evidence.json"
    run(client, "lower", OUT / "profile.json", "api.json", "lib.rs", cwd=directory, save=program)
    require(json_file(program)["programs"][0][1] == json_file(proof[2])["programs"][0][1],
            "logical control changed the original contract")
    jobs = directory / "jobs.json"
    run(LINK, "client", proof[1], program, save=jobs)
    run(client, "solve", jobs, save=evidence)
    env = artifact_env(public)
    src = directory / "LogicalClient.lean"
    shutil.copyfile(ROOT / "integration/limits/LogicalClient.lean", src)
    run("lean", "-R", directory, src, cwd=directory, env=env)
    print("proved the same logical postcondition by existence", flush=True)
    runtime = proof.copy()
    runtime[2:4] = [program, evidence]
    return run(LINK, *runtime, env=env, reject="a proof of existence has no runtime return operand")


def stale_direct(public, old, current):
    api = current / "integration/limits/proofs/public/api.json"
    now = current / "integration/limits/proofs/direct"
    before = old / "integration/limits/proofs/direct"
    root = current / "../examples/limits/client/src"
    env = artifact_env(public)

    def reject(ir, proof, reason):
        return run(LINK, "verify-closed", api, ir, proof, root / "consumer.rs", root / "lib.rs",
                   env=env, reject=reason)

    # Check old evidence, then the old intention with fresh matching
    # evidence under the new API. A successful printer is no proof.
    reject(now / "program.json", before / "proof.rs", "supplied text differs")
    ir = before / "program.json"
    fresh = put(current / "stale.proof.rs", json.loads(run(LINK, "client-source", api, ir)))
    require(digest(fresh) != digest(before / "proof.rs"), "stale text not refreshed")
    reject(ir, fresh, "target mismatch")


def negatives(public, stale, built, proof, cache):
    cur = OUT / "contract/tests"
    old = OUT / "private/tests"
    now = cur / "integration/limits/proofs"
    api = now / "public/api.json"
    original = json_file(api)
    env = artifact_env(public)
    errors = {}
    errors["old_export"] = run(LINK, "exports", api, now / "public/program.json",
                               force_cache_hit(cache, cur, old, "library"),
                               env=env, reject="target mismatch")
    forced = proof.copy()
    forced[3] = force_cache_hit(cache, cur, old, "client")
    errors["old_client"] = run(LINK, *forced, env=env, reject="target mismatch")
    errors["old_olean"] = run(LINK, *proof, env=artifact_env(stale),
                               reject="incompatible native statement Svr.Limits.LoadedHeader")
    for kind, diagnostic in [("opacity", "incompatible transparency"),
                             ("body", "predicate interpretation differs"),
                             ("model", "incompatible interpretation"),
                             ("id", "duplicate public ID")]:
        data = copy.deepcopy(original)
        d = data["definitions"][0]
        if kind == "opacity":
            d["transparency"] = "opaque"
        elif kind == "body":
            d["body"] = ["const", "True", []]
        elif kind == "model":
            data["profile"] = "different-model"
        else:
            data["laws"][1]["id"] = data["laws"][0]["id"]
        bad = put(cur / (kind + ".json"), data)
        errors[kind] = run(LINK, "client", bad, now / "client/program.json", reject=diagnostic)
    wrong = put(cur / "wrong.rs", (cur / "../examples/limits/provider/src/implementation.rs").read_text()
                .replace("{ b } else { a }", "{ a } else { b }"))
    errors["lesser"] = run(LINK, "provider", api, wrong, cur / "../examples/limits/provider/src/lib.rs",
                           env=artifact_env(built, public), reject="contract: maximum violated")
    bad = json_file(now / "client/program.json")
    bad["programs"][0][2]["invoke"][2][2][0] = ["var", 1]
    wrong = proof.copy()
    wrong[2] = put(cur / "wrong-call.json", bad)
    errors["trace"] = run(LINK, *wrong, env=env, reject="trace: arguments or callee differ")
    return errors


def public_solver(repo):
    """Select a named solver through Cargo metadata, then replay without it."""
    project = repo / "with-solver"
    shutil.copytree(repo.parent / "examples/limits", project)
    solver = project / "solver"
    shutil.copytree(repo / "integration/limits/solver/src", solver / "src")
    edit(project / "Cargo.toml", '"provider", "client"', '"provider", "client", "solver"')
    put(solver / "Cargo.toml", """[package]
name = "limit-tools"
edition = "2024"
version = "0.1.0"

[dependencies]
alaya = { path = "../../../crates/alaya", default-features = false, features = ["language"] }
limits = { path = "../provider", features = ["proofs"] }
serde_json = "1"
""")
    for package, binary in (("provider", "limits-export"), ("client", "limits-client")):
        with (project / package / "Cargo.toml").open("a") as manifest:
            manifest.write(f'\n[package.metadata.alaya.logic.solver]\npackage = "limit-tools"\nbin = "{binary}"\n')

    def verify(*args):
        output = run(ROOT.parent / "target/debug/cargo-alaya", *args,
                     "--offline", "--deny-unverified", "--message-format=json",
                     env=rust_env(CARGO_TARGET_DIR=str(OUT / "solver")), cwd=project)
        return sorted(event["module"] for event in map(json.loads, output.splitlines())
                      if event["reason"] == "alaya-proof" and event["theorems"])

    modules = verify("build", "-p", "limits", "-p", "limit-client", "--lib", "--all-features")
    require(modules == ["limit_client::consumer_laws", "limits::verification::limits"], modules)
    put(solver / "src/lib.rs", 'compile_error!("a closed proof tried to use search");\n')
    direct = verify("-p", "limit-client", "--example", "direct", "--features", "proofs",
                    "--locked", "--no-search")
    require(direct == ["direct::consumer_laws"], direct)
    print("Verified a project solver and replayed its public dependency without search.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh the installed inputs after verification")
    args = parser.parse_args()
    OUT.mkdir(exist_ok=True, parents=True)
    run(LINK, "catalog", save=OUT / "profile.json")
    history = {}
    with tempfile.TemporaryDirectory(prefix="svr-links-", dir=OUT) as scratch:
        repo = stage_workspace(Path(scratch)) / "tests"
        # The ordinary example is self-contained. The incremental search
        # experiment substitutes its own named solver at the same proof sites.
        for crate, name in (("client", "proofs.rs"), ("provider", "laws.rs")):
            shutil.copyfile(FIXTURES / "enclose" / name, repo / "../examples/limits" / crate / "src" / name)
        public_solver(repo)
        cache = repo / "cache"
        public = repo / "interface"
        stale = repo / "previous"
        built = repo / "verified"
        for folder in (cache, public, stale, built):
            folder.mkdir()
        # Exclude Lake's original example .oleans, including the provider,
        # even when they are present from an earlier build in this checkout.
        root = ROOT.parent / ".lake/build/lib/lean"
        tests = ROOT / ".lake/build/lib/lean"
        for export_dir in (public, stale):
            for lib in ("Svr", "Alaya", "LifetimeLogic"):
                (export_dir / lib).symlink_to(root / lib, target_is_directory=True)
        # Limit the client environment to public protocol and consumer code.
        # The implementation and its model are available only at link time.
        for folder in (public, stale, built):
            modules = ["LimitTest/Public", "LimitTest/Client", "LimitTest/Consumer"]
            if folder == built:
                modules.extend(["LimitTest/Implementation", "LimitTest/Assemble",
                                "Support/Reduction", "CompilerTest/Selection"])
            for module in modules:
                obj = Path(module + ".olean")
                (folder / obj).parent.mkdir(parents=True, exist_ok=True)
                (folder / obj).symlink_to(tests / obj)
        os.environ["LEAN_PATH"] = os.pathsep.join(
            path for path in os.environ["LEAN_PATH"].split(os.pathsep)
            if path and Path(path).resolve() not in {root.resolve(), tests.resolve()})
        for stage in SNAPSHOTS:
            out = OUT / stage / "tests"
            out.mkdir(parents=True, exist_ok=True)
            if stage == "private":
                shutil.copyfile(FIXTURES / "implementation.rs", repo / "../examples/limits/provider/src/implementation.rs")
            if stage == "contract":
                shutil.copyfile(public / "LimitExports.olean", stale / "LimitExports.olean")
                shutil.copyfile(FIXTURES / "laws.rs", repo / "../examples/limits/provider/src/laws.rs")
                # The stronger result adds a choice proof before the bounds.
                shutil.copyfile(FIXTURES / "direct.rs", repo / "../examples/limits/client/src/direct.rs")
            stage_sources(repo, out)
            history[stage] = build_rust(repo, out, cache)
            print(stage, {k: len(r["searched"]) for k, r in history[stage].items()}, flush=True)
            proof = verify(out, stage, public, built)
            print("linked", stage, flush=True)
        validate_history(history, args.write)
        stale_direct(public, OUT / "private/tests", OUT / "contract/tests")
        failures = negatives(public, stale, built, proof, cache)
        failures["logical_only"] = logical_only(repo, public, proof)
        report = {"search": history, "rejections": failures}
        if args.write:
            inputs = OUT / "initial/tests/integration/limits/proofs"
            for target in (ROOT / "integration/limits/proofs").glob("*/*"):
                source = inputs / target.relative_to(ROOT / "integration/limits/proofs")
                if source.is_file() and digest(source) != digest(target):
                    shutil.copyfile(source, target)
        put(OUT / "report.json", report)
        print("Verified current interfaces and all three links.", flush=True)


if __name__ == "__main__":
    main()
