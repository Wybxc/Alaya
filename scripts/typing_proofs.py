"""Explicit structural induction, pure patterns and covers under the STLC profile."""
import json
import subprocess

from expressions import CHECK, ROOT, run
from witness import ELAB, HOST, direct, require

OUT = ROOT / "out/typing"
SOURCE = ROOT / "crates/examples/src/typing.rs"
FROZEN = ROOT / "proofs/typing/program.json"
TEXT = SOURCE.read_text()
PROFILE = OUT / "profile.json"
FLAGS = ("--profile", "stlc")


def lower(name, text, reject=None):
    path = OUT / (name + ".rs")
    path.write_text(text)
    raw = run(ELAB, PROFILE, path, reject=reject)
    if reject is None:
        program = path.with_suffix(".json")
        program.write_text(raw)
        return program


def change(name, old, new, reject=None):
    require(old in TEXT, f"{name} mutation stale")
    return lower(name, TEXT.replace(old, new, 1), reject)


def statements(book):
    # The legacy declaration gives its preconditions no source names.
    return [dict(p[1], requires=[prop for _, prop in p[1]["requires"]])
            for p in book["programs"]]


def installed():
    subprocess.run(["rustfmt", "--check", "--edition", "2024", SOURCE], check=True)
    source = lower("source", TEXT)
    require(run(HOST, PROFILE, "typing") == FROZEN.read_text() == source.read_text(),
            "staging differs from installed typing proofs")
    book = json.loads(source.read_text())
    legacy = json.loads((ROOT / "proofs/lambda/program.json").read_text())
    require(statements(legacy) == statements(book) and book["exports"] == legacy["exports"],
            "changed a statement, export or decreasing argument")
    plans = json.loads(run(CHECK, *FLAGS, "plan", source))["plans"]
    require(all("assigned" in j for p in plans for j in p["jobs"]), "implicit proof request")
    cover = [j for j in plans[1]["jobs"] if "/App/" in j["claim"]["name"] and
             "/Function/" not in j["claim"]["name"] and
             "/Argument/" not in j["claim"]["name"] and j["role"] == "pre0"]
    require(len(cover) == 1 and cover[0]["assigned"]["steps"][-1][1][0] == "hyp",
            "missing explicit application step evidence")
    report = direct(source, flags=FLAGS, timeout=600)
    require([p["required"] for p in report] == [20, 38], "changed coverage")
    for proof in report:
        require("Tm.induction" in proof["dependencies"] and
                proof["theorem"] not in proof["dependencies"], "bad induction")
    require({"Typing.lift", "Typing.var_inv", "Typing.app_inv"} <=
            set(report[0]["dependencies"]), "lost the substitution argument")
    require({"lambda::substitution", "Step.application", "Typing.singleton"} <=
            set(report[1]["dependencies"]), "lost beta reduction")
    print("all 58 STLC roots replayed without search at the two original statements")


def negative():
    change("missing", "Step::application(reduces)", "Step::application(f,x,out)",
           "ambiguous or missing arguments")
    change("wrong", "Step::application(reduces)", "Step::application(ht)",
           "incompatible proposition shapes")
    change("leak", "preservation(hx, inner)", "preservation(hx, redex)",
           "unknown local evidence redex")
    change("duplicate", "(hf, hx)", "(hf, hf)", "duplicate fact hf")
    change("capture", "cons(a, dst), sub(up(sigma), body), b",
           "cons(a, dst), sub(sigma, body), b", "conflicting mathematical parameter")
    loop = change("circular", "let ih: proof!(typed(ctx, y, domain)) = preservation(hx, inner)",
                  "let ih = preservation(term, y, ctx, domain, hx, inner)")
    run(CHECK, *FLAGS, "plan", loop, reject="decreases: lambda::preservation")
    run(CHECK, *FLAGS, "--without", "Step.application", "plan", FROZEN,
        reject="coverage: unregistered principle Step.application")
    for name in ["missing_case", "missing_helper"]:
        b = json.loads(FROZEN.read_text())
        if name == "missing_case":
            app = b["programs"][1][2]["eliminate"][2][-1][2]
            while "eliminate" not in app:
                app = next(iter(app.values()))[-1]
            app["eliminate"][2].pop()
            reason = "coverage: wrong premise or arm count"
        else:
            del b["programs"][0]
            b["exports"].remove("lambda::substitution")
            reason = "lambda::substitution"
        file = OUT / (name + ".json")
        file.write_text(json.dumps(b))
        run(CHECK, *FLAGS, "plan", file, reject=reason)


def patterns():
    sample = """#[svr_proof::module]
    pub mod restrictions {
        pub fn project(p: Prop, parts: proof!(And(p, And(p,p)))) -> proof!(p) {
            let (first, (second, third)) = parts;
            #[using(second)] return second;
        }
        pub fn from_either(p: Prop, choice: proof!(Or(p,p))) -> proof!(p) {
            match proof::or(choice) {
                Left(h) => h,
                Right(h) => h,
            }
        }
    }"""
    current = lower("small", sample)
    report = direct(current, flags=FLAGS)
    require([p["required"] for p in report] == [5, 3], "missing projections or cover obligations")
    # The propositions are identical. Only the selected evidence is authorized.
    direct(lower("sibling", sample.replace("return second", "return third")),
           "unavailable or ambiguous evidence third", FLAGS)
    full = lower("cover_args", sample.replace("proof::or(choice)", "proof::or(p, p, choice)"))
    require(full.read_bytes() == current.read_bytes(), "cover inference changed the program")
    wrong = sample.replace("proof::or(choice)", "proof::or(p, p, And::intro(choice, choice))")
    direct(lower("wrong_evidence", wrong), "target mismatch", FLAGS)
    partial = lower("partial", sample.replace("proof::or(choice)", "proof::or(p, p, auto())"))
    direct(partial, "unfilled hole", FLAGS)


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    PROFILE.write_text(run(CHECK, *FLAGS, "catalog"))
    negative()
    patterns()
    installed()


if __name__ == "__main__":
    main()
