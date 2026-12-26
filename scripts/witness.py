"""Exercise total logical contracts and universal continuations with no search."""
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
import tempfile

from expressions import CHECK, ROOT, run

OUT = ROOT / "out/witness"
IR = ROOT / "proofs/witness/program.json"
SOURCE = ROOT / "crates/examples/src/witness.rs"
ELAB = ROOT / "target/debug/svr-elab"
HOST = ROOT / "target/debug/svr-examples"
PROFILE = OUT / "profile.json"
TEXT = SOURCE.read_text()


def require(ok, why):
    if not ok:
        raise AssertionError(why)


def write(name, value):
    path = OUT / name
    path.write_text(value if isinstance(value, str) else json.dumps(value))
    return path


def lower(name, text, reject=None):
    raw = run(ELAB, PROFILE, write(name + ".rs", text), reject=reject)
    if not reject:
        return write(name + ".json", raw)


def direct(file, reject=None, flags=(), timeout=180):
    # Keep only the fixed input in the fresh verifier's working directory.
    # The executable search path is empty. LEAN_PATH still points to imports.
    with tempfile.TemporaryDirectory() as folder:
        Path(folder, "program.json").write_bytes(file.read_bytes())
        result = subprocess.run([CHECK, *flags, "check", "--no-search", "program.json"],
                                cwd=folder, env=dict(os.environ, PATH=folder),
                                capture_output=True, text=True, timeout=timeout)
        log = result.stdout + result.stderr
        if reject:
            require(result.returncode == 1 and reject in log, (file.name, reject, log[:350]))
            print("rejected", file.stem, reject)
            return
        require(result.returncode == 0, (file.name, log[:350]))
        data = json.loads(result.stdout)
        require(data["ok"] is True, "missing installed proof")
        return data["theorems"]


def extra(body):
    # Isolate the provider and the particular client being tested.
    start = TEXT.index("    #[theorem]\n    #[using(h)]")
    end = TEXT.index("    // The continuation")
    return "#[svr_proof::module]\npub mod witness {\n" + TEXT[start:end] + body + "}\n"


def positives():
    source = lower("book", TEXT)
    require(source.read_bytes() == IR.read_bytes() and
            run(HOST, PROFILE, "witness") == IR.read_text(), "stale witness program")
    report = direct(source)
    plans = json.loads(run(CHECK, "plan", source))["plans"]
    require(len(report) == len(plans) == 5, "missing contract")
    for theorem, plan in zip(report, plans):
        require(theorem["theorem"] == plan["claim"]["name"], "changed identity")
        require(all("assigned" in j for j in plan["jobs"]), "unexpected hole")
        if theorem["theorem"] == "witness::map":
            require(theorem["required"] == 2 and
                    set(theorem["dependencies"]) == {"witness::unpack", "proof.obtain"},
                    "the client must use the original provider and its universal elimination")
            continue
        require(plan["assembly"] is None and not plan["claim"]["allowed"] and
                not theorem["dependencies"], "a direct judgment must have no helper alias")
    unpack = plans[2]["jobs"][0]
    require(unpack["role"] == "exists" and unpack["claim"]["hypotheses"] == [unpack["claim"]["target"]]
            and unpack["claim"]["vars"] == [["arr", ["param", 0], ["prop"]]]
            and unpack["assigned"]["steps"] == [[0, ["hyp", 0]]], "unpack did not use h alone")
    print("five native laws from program text only, including an arbitrary witness and its client")


def negatives():
    # A provable target is still rejected if the stated proof is wrong.
    bad_post = TEXT.replace("#[ensures(r(result))]", "#[ensures(result == result)]")
    direct(lower("wrong-post", bad_post), "target mismatch")
    direct(lower("no-proof", TEXT.replace("return_proof!(h);", "")), "witness: missing return")
    direct(lower("hole", TEXT.replace("return_proof!(h);", "return_proof!(_);")), "unfilled hole")
    direct(lower("unauthorized", TEXT.replace("#[using(h)]", "#[using()]")),
           "scope: unavailable or ambiguous evidence h")
    direct(lower("bad-assertion", TEXT.replace("return_proof!(h);",
           "assert!(False, h); return_proof!(h);")), "target mismatch")
    direct(lower("early-body", TEXT.replace("return_proof!(h);",
           "assert!(False, h); by_contract!(_);")), "must be the entire body")
    lower("out-of-scope", TEXT.replace("return_proof!(h);", "by_contract!(h);"),
          "unknown local evidence")
    lower("unit-witness", TEXT.replace("by_contract!(forall(|p: Prop| imply(p, |h| h)))",
          "return_proof!(_)"), "requires a logical return type")
    lower("after-return", TEXT.replace("return_proof!(h);", "return_proof!(h); assert!(False);"),
          "expected a single terminal proof")
    lower("value-as-proof", TEXT.replace("step(a, ha)", "step(a, a)"), "unknown local evidence a")
    lower("proof-as-value", TEXT.replace("step(a, ha)", "step(ha, ha)"), "unknown value ha")
    lower("duplicate-pair", TEXT.replace("let (a, ha)", "let (a, a)"), "distinguish the result")
    direct(lower("wrong-step", TEXT.replace("step(a, ha)", "step(a, found)")), "unavailable")
    direct(lower("no-step", TEXT.replace("using(ha, step)", "using(ha)")), "unavailable")
    data = json.loads(IR.read_text())
    branch = deepcopy(data)
    expr = branch["programs"][0][2]["contract"][1][2][0]
    expr["result"] = expr["lets"][0][0]
    direct(write("assumption-escape.json", branch), "undischarged local context")
    for what in ["contract", "conclude"]:
        dupe = deepcopy(data)
        i = 0 if what == "contract" else 2
        proofs = dupe["programs"][i][2][what][1][2]
        proofs.append(proofs[0])
        expected = "expected one proof expression" if what == "contract" else "expected an existence proof"
        direct(write("extra-" + what + ".json", dupe), expected)
    direct(lower("arbitrary", extra("""
    #[theorem]
    #[requires(h, r(favorite))]
    #[ensures(result == favorite)]
    pub fn pick<A>(r: fn(A) -> Prop, favorite: A) -> A {
        #[proof(Exists::intro(Exists(|x: A| r(x)), favorite, h))]
        let a = unpack(r);
        #[proof(Eq::refl(favorite))]
        return a;
    }
    """)), "target mismatch")
    direct(lower("unique", extra("""
    #[theorem]
    #[requires(h, Exists(|a: A| r(a)))]
    #[ensures(Forall(|x: A| Imp(r(x), Forall(|y: A| Imp(r(y), x == y)))))]
    pub fn unique<A>(r: fn(A) -> Prop) {
        #[proof(h)]
        let a = unpack(r);
        #[proof(h)]
        let b = unpack(r);
        assert!(a == b, Eq::refl(a));
        exact!(a);
    }
    """)), "next/next/assert / conclusion: target mismatch")
    direct(lower("escape", extra("""
    #[theorem]
    #[requires(h, Exists(|a: A| r(a)))]
    #[ensures(Forall(|x: A| r(x)))]
    pub fn all<A>(r: fn(A) -> Prop) {
        exact!(Exists::elim(h, forall(|a: A| imply(r(a), |ha| ha)), Forall(|x: A| r(x))));
    }
    """)), "branch must discharge the witness")
    direct(lower("another-scope", extra("""
    #[theorem]
    #[requires(h, Exists(|a: A| r(a)))]
    #[ensures(Forall(|x: A| r(x)))]
    pub fn all<A>(r: fn(A) -> Prop) {
        #[proof(h)]
        let a = unpack(r);
        exact!({ let known = a; forall(|x: A| weaken(known)) });
    }
    """)), "target mismatch")


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    write("profile.json", run(CHECK, "catalog"))
    positives()
    negatives()


if __name__ == "__main__":
    main()
