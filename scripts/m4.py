"""Build three real Cargo snapshots, record search calls and independently link all proofs."""
import copy
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "out/cross"
FIXTURES = ROOT / "experiments/limits"
LINK = ROOT / ".lake/build/bin/svr-link"
SNAPSHOTS = ("initial", "private", "contract")
ARTIFACTS = ("LimitExports", "LimitClient", "LimitProvider", "LimitLink")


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
    p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=300)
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
    expected = [j["claim"]["name"] for p in json_file(jobs)["plans"] for j in p["jobs"]]
    require(sorted(activity["searched"] + activity["reused"]) == sorted(expected),
            "incomplete solver accounting")
    require(len(json_file(answer)["answers"]) == len(expected), "missing evidence")
    return activity


def direct_client(out, header, client, isolated):
    # Lower the real proof-only Cargo binary with only the basis and API
    # in scope. The public link, including both mathematical signatures,
    # is determined by the verifier again below.
    folder = out / "proofs/limits/direct"
    program = folder / "program.json"
    run(client, "lower-explicit", "profile.json", "api.json", cwd=isolated, save=program)
    jobs = json.loads(run(LINK, "client", header, program, save=out / "direct.jobs.json"))["plans"]
    ordinary = json_file(out / "client.jobs.json")["plans"]
    require(len(jobs) == len(ordinary) == 2 and all(
        new["claim"]["target"] == old["claim"]["target"] for old, new in zip(ordinary, jobs)),
        "client statements changed")
    check_direct(jobs, out.name == "contract")
    text = json.loads(run(LINK, "client-source", header, program))
    put(folder / "proof.rs", text)


def check_direct(plans, exact):
    require([len(p["jobs"]) for p in plans] == [8, 2]
            and all("assigned" in j for p in plans for j in p["jobs"]),
            "an explicit client needs all ten assignments")
    first = plans[0]["jobs"]
    require([len(j["claim"]["vars"]) for j in first] == [4, 4] + [5] * 6,
            "a later runtime result reached an earlier proof")
    for j, side in zip(first, ["first", "second"] * 2):
        path = ["hyp"] + (["second"] if exact else []) + [side]
        require(j["claim"]["allowed"] == [] and
                [s[1][0] for s in j["assigned"]["steps"]] == path,
                "a tuple projection changed its premise or gained a rule")


def verify_direct(out, fresh, api, client):
    folder = out / "proofs/limits/direct"
    args = [api, folder / "program.json", folder / "proof.rs", client / "consumer.rs", client / "lib.rs"]
    # The process has no solver on PATH. Its Lean path contains only
    # the framework and current public artifact, never the provider.
    with tempfile.TemporaryDirectory(prefix="verify-direct-", dir=out) as work:
        report = json.loads(run(LINK, "verify-closed", *args, env=dict(fresh, PATH=work),
                                cwd=work, save=out / "direct-replay.json"))
    require(report["ok"] and [p["required"] for p in report["theorems"]] == [8, 2]
            and set(report["theorems"][0]["dependencies"]) ==
            {"limits::maximum", "limits::through", "Int.le_trans", "Int.le_refl", "proof.cut", "proof.obtain"},
            "unexpected explicit proof or dependencies")
    print("direct client replayed, 8 + 2 authored obligations, no search", flush=True)


def build_rust(repo, out, cache):
    env = dict(os.environ, CARGO_TARGET_DIR=str(OUT / "cargo"))
    cargo = ("--offline", "--locked", "-p", "svr-limits", "-p", "svr-limit-client")
    run("cargo", "test", *cargo, cwd=repo, env=env)
    run("cargo", "build", *cargo, "--features", "proofs", cwd=repo, env=env)
    provider = OUT / "cargo/debug/limits-export"
    client = OUT / "cargo/debug/limits-client"
    pub = out / "proofs/limits/public"
    consumer = out / "proofs/limits/client"
    pub.mkdir(parents=True, exist_ok=True)
    consumer.mkdir(parents=True, exist_ok=True)
    header, profile = pub / "api.json", OUT / "profile.json"
    run(provider, "export", profile, header, pub / "program.json", cwd=out)
    library_activity = cache_step(out, cache, "library", provider, header, pub / "program.json")
    # There is no crate source, provider proof or certificate in this process's cwd.
    isolated = repo / "client-input"
    isolated.mkdir(exist_ok=True)
    shutil.copyfile(profile, isolated / "profile.json")
    shutil.copyfile(header, isolated / "api.json")
    run(client, "lower", "profile.json", "api.json", cwd=isolated, save=consumer / "program.json")
    client_activity = cache_step(out, cache, "client", client, header, consumer / "program.json")
    direct_client(out, header, client, isolated)
    return {"library": library_activity, "client": client_activity}


def lean_module(name, root, emitted, env):
    target = emitted / (name + ".olean")
    src = root / (name + ".lean")
    shutil.copyfile(ROOT / src.name, src)
    log = run("lean", "-R", root, "-o", target, src, cwd=root, env=env)
    require("depends on axioms:" in log and "sorryAx" not in log, (name, log))
    put(root / (name + ".log"), log)


def stage_sources(repo, out):
    for crate, files in {"limits": ["lib.rs", "implementation.rs", "laws.rs"],
                         "limit-client": ["lib.rs", "consumer.rs", "proofs.rs", "direct.rs"]}.items():
        for file in files:
            rel = Path("crates") / crate / "src" / file
            (out / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(repo / rel, out / rel)


def verify(out, stage, public, built):
    pub = out / "proofs/limits/public"
    consumer = out / "proofs/limits/client"
    library = out / "crates/limits/src"
    client = out / "crates/limit-client/src"
    api = pub / "api.json"
    proof = ["verify", api, consumer / "program.json", consumer / "evidence.json",
             client / "consumer.rs", client / "lib.rs"]
    env = artifact_env(public, built)
    before = {n: (digest(p), p.stat().st_mtime_ns)
              for n in ARTIFACTS if (p := built / (n + ".olean")).exists()}
    if stage == "private":
        before["LimitExports"] = (digest(public / "LimitExports.olean"),
                                  (public / "LimitExports.olean").stat().st_mtime_ns)
        # Recheck the unchanged public evidence in a disposable environment.
        run(LINK, "exports", api, pub / "program.json", pub / "evidence.json",
            env=env, save=out / "library-replay.json")
    else:
        lean_module("LimitExports", out, public, env)
    # Only the public .olean and the system libraries are on the client import path.
    fresh = artifact_env(public)
    report = json.loads(run(LINK, *proof, env=fresh, save=out / "client-replay.json"))
    require(report["ok"] and {"limits::maximum", "limits::through"}.issubset(
        report["theorems"][0]["dependencies"]), "client did not use both exports")
    verify_direct(out, fresh, api, client)
    if stage != "private":
        lean_module("LimitClient", out, built, fresh)
    else:
        for n, where in [("LimitExports", public), ("LimitClient", built)]:
            p = where / (n + ".olean")
            require(before[n] == (digest(p), p.stat().st_mtime_ns), f"recompiled {n}")
    run(LINK, "provider", api, library / "implementation.rs", library / "lib.rs",
        env=env, save=out / "provider-replay.json")
    lean_module("LimitProvider", out, built, env)
    lean_module("LimitLink", out, built, env)
    return proof


def compare(old, new, rel, same=True):
    require((digest(old / rel) == digest(new / rel)) == same, f"unexpected change at {rel}")


def validate_history(history):
    old, private, changed = [OUT / s for s in SNAPSHOTS]
    for name in ("crates/limit-client/src/consumer.rs", "crates/limit-client/src/proofs.rs",
                 "proofs/limits/client/program.json"):
        compare(ROOT, old, name)
        compare(old, private, name)
        compare(private, changed, name)
    direct = "crates/limit-client/src/direct.rs"
    for path in [direct, "proofs/limits/direct/program.json", "proofs/limits/direct/proof.rs"]:
        compare(ROOT, old, path)
        compare(old, private, path)
        compare(private, changed, path, False)
    require(digest(FIXTURES / "direct.rs") == digest(changed / direct), "different direct client")
    for path in ["program.json", "proof.rs"]:
        compare(FIXTURES / "contract/direct", changed / "proofs/limits/direct", path)
    for path in ["implementation.rs", "laws.rs"]:
        require(digest(FIXTURES / path) == digest(changed / "crates/limits/src" / path),
                f"unexpected experiment variant {path}")
    compare(old, private, "crates/limits/src/laws.rs")
    compare(private, changed, "crates/limits/src/laws.rs", False)
    compare(old, private, "crates/limits/src/implementation.rs", False)
    compare(private, changed, "crates/limits/src/implementation.rs")
    for file in ("public/api", "public/evidence", "public/program", "client/evidence"):
        rel = f"proofs/limits/{file}.json"
        compare(ROOT, old, rel)
        compare(old, private, rel)
        compare(private, changed, rel, False)
        compare(FIXTURES / "contract", changed / "proofs/limits", file + ".json")
    for role in ("library", "client"):
        require(not history["initial"][role]["reused"], "expected cold search")
        require(not history["private"][role]["searched"], "private change leaked through API")
        require(history["contract"][role]["searched"] and history["contract"][role]["reused"],
                "public change must affect a strict subset")
    for role, law in [("library", "limits::maximum/"), ("client", "consumer_laws::three/")]:
        require(all(k.startswith(law) for k in history["contract"][role]["searched"]),
                "unrelated search")
    require(history["initial"]["client"]["solvers"]["enclose"] == 2, "missing domain strategy")


def force_cache_hit(cache, out, old, role):
    # Keep *all* current keys and replace only the suggestions. Simulate
    # an untrusted cache that insists these old proofs are current.
    where, tool = {"library": ("public", "limits-export"),
                   "client": ("client", "limits-client")}[role]
    stored = json_file(cache / (role + ".json"))
    previous = old / "proofs/limits" / where / "evidence.json"
    answers = json_file(previous)["answers"]
    require(set(stored) == {name for name, _ in answers}, "changed cache names")
    for name, cert in answers:
        stored[name]["suggestion"] = cert
    corrupt = put(out / (role + ".forced-cache.json"), stored)
    forged = out / (role + ".forced-evidence.json")
    report = out / (role + ".forced-search.json")
    run(OUT / "cargo/debug" / tool, "cached", out / (role + ".jobs.json"), corrupt, report,
        save=forged)
    activity = json_file(report)
    require(not activity["searched"] and sorted(activity["reused"]) == sorted(stored),
            "stale-replay test did not force all cache hits")
    require(forged.read_bytes() == previous.read_bytes(), "unexpected substitute evidence")
    return forged


def logical_only(repo, public, proof):
    """Prove exactly the original relation, then require a runtime operand."""
    src = repo / "crates/limit-client/src/proofs.rs"
    edit(src, "limits::through(a, b, mid, top);", "let first_pair = limits::through(a, b, mid, top);")
    edit(src, "return top;", """return_proof!(Exists::intro(
            Exists(|z: Int| cap(a, b, z) && cap(b, c, z)),
            top,
            And::intro(first_pair, last_pair)
        ));""")
    cargo = dict(os.environ, CARGO_TARGET_DIR=str(OUT / "cargo"))
    run("cargo", "build", "--offline", "--locked", "-p", "svr-limit-client",
        "--features", "proofs", cwd=repo, env=cargo)
    client = OUT / "cargo/debug/limits-client"
    directory = OUT / "logical-only"
    directory.mkdir(exist_ok=True)
    (directory / "api.json").write_bytes(proof[1].read_bytes())
    shutil.copyfile(src, directory / "proofs.rs")
    program = directory / "program.json"
    evidence = directory / "evidence.json"
    run(client, "lower", OUT / "profile.json", "api.json", cwd=directory, save=program)
    require(json_file(program)["programs"][0][1] == json_file(proof[2])["programs"][0][1],
            "logical control changed the original contract")
    jobs = directory / "jobs.json"
    run(LINK, "client", proof[1], program, save=jobs)
    run(client, "solve", jobs, save=evidence)
    env = artifact_env(public)
    src = directory / "LogicalClient.lean"
    shutil.copyfile(ROOT / "scripts/LogicalClient.lean", src)
    log = run("lean", "-R", directory, src, cwd=directory, env=env)
    require("depends on axioms:" in log and "sorryAx" not in log, "pure control not verified")
    put(directory / "logical.log", log)
    print("proved the same logical postcondition by existence", flush=True)
    runtime = proof.copy()
    runtime[2:4] = [program, evidence]
    return run(LINK, *runtime, env=env, reject="a proof of existence has no runtime return operand")


def stale_direct(public, old, current):
    api = current / "proofs/limits/public/api.json"
    now = current / "proofs/limits/direct"
    before = old / "proofs/limits/direct"
    root = current / "crates/limit-client/src"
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


def negatives(public, stale, proof, cache):
    cur = OUT / "contract"
    old = OUT / "private"
    now = cur / "proofs/limits"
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
            data["theorems"][0]["id"] = data["contracts"][0]["id"]
        bad = put(cur / (kind + ".json"), data)
        errors[kind] = run(LINK, "client", bad, now / "client/program.json", reject=diagnostic)
    wrong = put(cur / "wrong.rs", (cur / "crates/limits/src/implementation.rs").read_text()
                .replace("{ b } else { a }", "{ a } else { b }"))
    errors["lesser"] = run(LINK, "provider", api, wrong, cur / "crates/limits/src/lib.rs",
                           env=env, reject="contract: maximum violated")
    bad = json_file(now / "client/program.json")
    bad["programs"][0][2]["invoke"][2][2][0] = ["var", 1]
    wrong = proof.copy()
    wrong[2] = put(cur / "wrong-call.json", bad)
    errors["trace"] = run(LINK, *wrong, env=env, reject="trace: arguments or callee differ")
    return errors


def main():
    OUT.mkdir(exist_ok=True, parents=True)
    run(LINK, "catalog", save=OUT / "profile.json")
    history = {}
    with tempfile.TemporaryDirectory(prefix="svr-m4-", dir=OUT) as scratch:
        repo = Path(scratch)
        for n in ("Cargo.toml", "Cargo.lock", "rust-toolchain.toml"):
            shutil.copyfile(ROOT / n, repo / n)
        shutil.copytree(ROOT / "crates", repo / "crates", copy_function=shutil.copyfile)
        cache = repo / "cache"
        public = repo / "interface"
        stale = repo / "previous"
        built = repo / "verified"
        for folder in (cache, public, stale, built):
            folder.mkdir()
        # Exclude Lake's original example .oleans, including the provider,
        # even when they are present from an earlier build in this checkout.
        root = ROOT / ".lake/build/lib/lean"
        (public / "Svr").symlink_to(root / "Svr", target_is_directory=True)
        (stale / "Svr").symlink_to(root / "Svr", target_is_directory=True)
        os.environ["LEAN_PATH"] = os.pathsep.join(
            path for path in os.environ["LEAN_PATH"].split(os.pathsep)
            if path and Path(path).resolve() != root.resolve())
        for stage in SNAPSHOTS:
            out = OUT / stage
            if stage == "private":
                edit(repo / "crates/limits/src/implementation.rs",
                     "if a > b { a } else { b }", "if a <= b { b } else { a }")
            if stage == "contract":
                shutil.copyfile(public / "LimitExports.olean", stale / "LimitExports.olean")
                edit(repo / "crates/limits/src/laws.rs", "#[ensures(a <= result && b <= result)]",
                     "#[ensures((result == a || result == b) && (a <= result && b <= result))]")
                # The stronger result adds a choice proof before the bounds.
                direct = repo / "crates/limit-client/src/direct.rs"
                edit(direct, "(mid, (a_mid, b_mid))", "(mid, (_, (a_mid, b_mid)))")
                edit(direct, "(top, (mid_top, c_top))", "(top, (_, (mid_top, c_top)))")
            stage_sources(repo, out)
            history[stage] = build_rust(repo, out, cache)
            print(stage, {k: len(r["searched"]) for k, r in history[stage].items()}, flush=True)
            proof = verify(out, stage, public, built)
            print("linked", stage, flush=True)
        validate_history(history)
        stale_direct(public, OUT / "private", OUT / "contract")
        failures = negatives(public, stale, proof, cache)
        failures["logical_only"] = logical_only(repo, public, proof)
        report = {"search": history, "rejections": failures}
        put(OUT / "report.json", report)
        require(report == json_file(ROOT / "measurements/m4.json"), "unexpected search or rejection history")
        print("Verified current interfaces and all three links.", flush=True)


if __name__ == "__main__":
    main()
