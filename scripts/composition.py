"""Check replacement of a subexpression with the outer theorem held fixed."""
from copy import deepcopy
import json

from expressions import CHECK, ROOT, run
from witness import ELAB, HOST, direct, require

OUT = ROOT / "out/blocks"
IR = ROOT / "proofs/blocks/program.json"
PROFILE = OUT / "profile.json"
SOURCE = (ROOT / "crates/examples/src/composition.rs").read_text()
CHAIN = SOURCE.split("\n    #[theorem]\n    #[requires(h, p)]")[0] + "}\n"
SUB = CHAIN[CHAIN.index("proof!(a == b"):CHAIN.index(", h2));")]
SOLVE = ROOT / "target/debug/svr-solve"


def write(name, data):
    path = OUT / name
    path.write_text(data if isinstance(data, str) else json.dumps(data))
    return path


def lower(label, source, reject=None):
    raw = run(ELAB, PROFILE, write(label + ".rs", source), reject=reject)
    if not reject:
        return write(label + ".json", raw)


def plan(ir):
    return json.loads(run(CHECK, "plan", ir))["plans"]


def positives():
    full = lower("blocks", SOURCE)
    require(full.read_bytes() == IR.read_bytes() and run(HOST, PROFILE, "composition") == IR.read_text(),
            "file reader, Rust host and native book disagree")
    reports = direct(full)
    plans = plan(full)
    require([r["required"] for r in reports] == [1, 5, 3, 2, 5, 2], "lost a required step")
    require(all("assigned" in j for p in plans for j in p["jobs"]), "unexpected hole")
    require(set(reports[1]["dependencies"]) == {"composition::flip", "proof.cut", "proof.if"},
            "the block must use the original lemma and both arms")
    require([j["role"] for j in plans[5]["jobs"]] == ["exists", "exists"],
            "the inner and outer results must both be logical")
    print(len(reports), "checked programs, including nested proof and value binders")


def replacements():
    fixed = json.loads(lower("block", CHAIN).read_text())
    contract = fixed["programs"][1][1]
    for name, expr in [("term", "Eq::symm(h1)"), ("hole", "_")]:
        ir = lower(name, CHAIN.replace(SUB, expr))
        original, new = fixed["programs"][1], json.loads(ir.read_text())["programs"][1]
        require(contract == new[1], "different public contract")
        site = original[2]["subproof"][3]["ret"]
        require(site[2][:2] == new[2]["ret"][2][:2], "different outer solver or permissions")
        claim = plan(ir)[1]["claim"]
        require(claim["target"] == plan(OUT / "block.json")[1]["claim"]["target"],
                "different assembled target")
        if expr != "_":
            direct(ir)
            continue
        direct(ir, "unfilled hole")
        jobs = write("residual.json", run(CHECK, "plan", ir))
        receipt = write("receipt.json", run(SOLVE, jobs))
        require(json.loads(run(CHECK, "check", ir, receipt))["ok"], "hole replay failed")
    print("same transitivity judgment with a block, a term and a search hole")


def negatives():
    direct(lower("bad-step", CHAIN.replace("exact!(ab);", "exact!(h1);")), "target mismatch")
    direct(lower("bad-cut", CHAIN.replace("have!(ba, b == a, h1);",
            "assert!(False, h1); have!(ba, b == a, h1);")), "target mismatch")
    direct(lower("unfinished", CHAIN.replace("exact!(ab);", "exact!(_);")), "unfilled hole")
    direct(lower("unavailable-rule", CHAIN.replace("h1, h2, flip", "h1, h2")),
           "permission: composition::flip")
    direct(lower("unavailable-fact", CHAIN.replace("h1, h2, flip", "h2, flip")),
           "unavailable or ambiguous evidence h1")
    lower("escape", CHAIN.replace("}), h2));", "}), ab));"), "unknown local evidence ab")
    full = json.loads(IR.read_text())
    missing = deepcopy(full)
    missing["programs"][1][2]["subproof"][2]["eliminate"][2].pop()
    direct(write("missing.json", missing), "wrong premise or arm count")
    bad = deepcopy(full)
    root = bad["programs"][1][2]["subproof"]
    root[3]["ret"][2][2][0]["lets"][0][2]["local_fact"] = "h1"
    direct(write("orphan.json", bad), "subproof needs one consuming expression")
    escape = deepcopy(full)
    # Even though the result is p, a second mention after the assertion
    # cannot reuse the temporary local proof as another premise.
    nested = escape["programs"][4][2]["subproof"][2]["subproof"]
    tail = nested[3]["establish"][4]["ret"][2][2][0]
    tail["lets"][0][2]["local_fact"] = nested[1]["id"]
    direct(write("escape.json", escape), "unavailable or ambiguous evidence")


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    write("profile.json", run(CHECK, "catalog"))
    positives()
    replacements()
    negatives()


if __name__ == "__main__":
    main()
