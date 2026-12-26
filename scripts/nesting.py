"""Check higher-order use and the contexts of anonymous proof functions."""
import json

from expressions import CHECK, ROOT, run
from styles import rustc
from witness import ELAB, HOST, direct, require

OUT = ROOT / "out/nesting"
SOURCE = ROOT / "crates/examples/src/nesting.rs"
MORE = ROOT / "crates/proof/tests/fixtures/nesting.rs"
FROZEN = ROOT / "proofs/nesting/program.json"
PROFILE = OUT / "profile.json"


def lower(name, path=SOURCE, old="", new="", reject=None):
    text = path.read_text()
    if old:
        require(old in text, f"stale trial {name}")
        text = text.replace(old, new, 1)
    rust = OUT / f"{name}.rs"
    rust.write_text(text)
    value = run(ELAB, PROFILE, rust, reject=reject)
    if reject is None:
        program = rust.with_suffix(".json")
        program.write_text(value)
        return program


def law(path, name):
    programs = json.loads(path.read_text())["programs"]
    [result] = [p[1] for p in programs if p[1]["id"].endswith("::" + name)]
    del result["id"]
    return result


def installed():
    for path in (SOURCE, MORE):
        run("rustfmt", "--check", "--edition", "2024", path)
    source = lower("source")
    require(run(HOST, PROFILE, "nesting") == FROZEN.read_text() == source.read_text(),
            "different staged and installed programs")
    for module, name in [("functions", "map"), ("blocks", "by_cases")]:
        require(law(source, name) == law(ROOT / f"proofs/{module}/program.json", name),
                "the new layout changed the declaration")
    plans = json.loads(run(CHECK, "plan", source))["plans"]
    require(all("assigned" in j for p in plans for j in p["jobs"]), "implicit proof request")
    require([j["role"] for j in plans[1]["jobs"]] == ["assert", "post", "exists"],
            "lost a body or the outer result")
    require([j["role"] for j in plans[2]["jobs"]] == ["pre0", "post", "post", "post"],
            "lost a case or the outer result")
    reports = direct(source)
    require([r["required"] for r in reports] == [2, 3, 4, 1], "missing coverage")
    require("proof.obtain" in reports[0]["dependencies"] and
            "nesting::map" in reports[1]["dependencies"] and
            "proof.or" in reports[2]["dependencies"], "missing logical dependency")
    print("nested blocks and closures replayed at the original map and by_cases judgments")


def references():
    rustc(MORE, OUT)
    cases = lower("more", MORE)
    explicit = lower("types", MORE, "= strengthen;", "= strengthen::<A>;")
    require(cases.read_bytes() == explicit.read_bytes(), "different polymorphic specializations")
    results = direct(cases)
    require("proof.if" in results[0]["dependencies"] and
            "steps::strengthen" in results[-1]["dependencies"], "missing rule reference")
    denied = lower("excluded", MORE, "let law:", "#[using(h)] let law:")
    run(CHECK, "plan", denied, reject="rule steps::strengthen is not allowed")
    wrong = lower("conflict", MORE, "= strengthen;", "= strengthen::<Int>;")
    direct(wrong, "target mismatch")
    lower("wrong_sibling", MORE, "|x, hx| back(hx)", "|y, hy| back(hx)",
          "unknown local evidence hx")
    lower("witness", MORE, "Exists(|y: A| s(y))", "s(x)", "unknown value x")
    print("quantified values, arbitrary witnesses, sibling contexts and type arguments checked")


def negative():
    for name, old, new, error in [
        ("assumption", "|x, hx|", "|x: A, hx: proof!(s(x))|", "binder annotation conflicts"),
        ("type", "|x, hx|", "|x: Int, hx|", "binder annotation conflicts"),
        ("empty", "|x, hx|", "||", "expected a plain proof closure"),
        ("async", "|x, hx|", "async |x, hx|", "expected a plain proof closure"),
        ("too_many", "|x, hx|", "|x, hx, extra|", "expected a universal or implicational"),
        ("capture", "|x, hx|", "|x, r|", "duplicate proof binder r"),
        ("shadow", "|x| (Eq::refl(x), h)", "|h| (Eq::refl(h), h)", "duplicate proof binder h"),
        ("self", "|x| (Eq::refl(x), h)", "strengthen", "cannot pass a recursive reference"),
        ("value", "|x| (Eq::refl(x), h)", "|x| (Eq::refl(x), x)", "unknown local evidence x"),
        ("sibling", "right(hq)", "left(hp)", "unknown local evidence hp"),
        ("mono", "first(hx)", "first::<A>(hx)", "a hypothesis is monomorphic"),
    ]:
        lower(name, SOURCE, old, new, error)
    for name, old, new, error in [
        ("incomplete", "Right(hq) => right(hq),", "", "coverage: wrong premise or arm count"),
        ("deny", "map(found, |x, hx|", "#[using(map, found, second)] return map(found, |x, hx|",
         "unavailable or ambiguous evidence first"),
    ]:
        run(CHECK, "plan", lower(name, SOURCE, old, new), reject=error)
    for name, old, new, error in [
        ("bad_assert", "let hs = first(hx);", "assert!(s(x), hx); let hs = first(hx);",
         "target mismatch"),
        ("wrong_branch", "right(hq)", "left(hq)", "application: wrong premise"),
        ("missing_apply", "second(hs)", "second", "target mismatch"),
    ]:
        direct(lower(name, SOURCE, old, new), error)


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True, parents=True)
    PROFILE.write_text(run(CHECK, "catalog"))
    installed()
    references()
    negative()
