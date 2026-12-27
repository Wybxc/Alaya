"""Keep readable examples in sync with the staged programs we actually replay."""
import argparse
import json
import re
import subprocess

from expressions import CHECK, ROOT, run
from witness import ELAB, direct, require

CORPUS = ROOT / "corpus"
OUT = ROOT / "out/styles"
SOLVE = ROOT / "target/debug/svr-solve"
SAMPLE = re.compile(r"<!-- sample (\w+) (closed|search|legacy|draft|rejected|logical) -->.*?<!-- /sample -->", re.S)
STATUS = {
    "closed": "Replayed without search",
    "search": "Replayed with explicit holes",
    "logical": "Replayed as a logical theorem, rejected as a runtime trace",
    "legacy": "Legacy comparison, replayed with implicit search",
    "draft": "Layout draft, rustfmt only",
    "rejected": "Compiled and lowered, rejected by the planner",
}
REJECTIONS = {("trans", "rows"): "calc: missing composition rule for Eq"}

# Pick an independently installed reference law before reading a candidate.
REFERENCES = {
    "map": ("functions", [3]),
    "compose": ("nesting", [0, 1]),
    "replacement": ("nesting", [1]),
    "trans": ("functions", [0]),
    "unpack": ("functions", [1]),
    "two_steps": ("functions", [4]),
    "le_chain": ("calculations", [0]),
    "reverse_reverse": ("fundamentals", [0, 1, 2]),
    "recursion": ("structural", [0, 1, 2]),
    "append_assoc": ("structural", [0]),
    "filter_length_le": ("induction", [0]),
    "transport": ("induction", [0]),
    "decision": ("induction", [0]),
    "simplifier": ("simplification", [0]),
    "zero": ("smart_add", [0]),
    "variables": ("substitution_law", [0, 1]),
    "eval_subst": ("induction", [1]),
    "environment": ("induction", [1]),
    "substitution": ("typing", [0]),
    "preservation": ("typing", [0, 1]),
}


def laws(topic):
    fixture, indices = REFERENCES[topic]
    path = ROOT / "proofs" / fixture / "program.json"
    if topic == "simplifier":
        path = ROOT / "fixtures/m2/law.program.json"
    book = json.loads(path.read_text())
    result = [book["programs"][i][1] for i in indices]
    if topic == "le_chain":
        result[0]["id"] = "order::le_chain"
    if topic == "replacement":
        result[0]["id"] = "replacement::compose"
    return result


def examples(topic, update):
    folder = CORPUS / topic
    readme = folder / "README.md"
    original = readme.read_text()
    entries = []
    files = {p.stem: p for p in folder.glob("*.rs")}
    workspace = {"simplifier": ("simplification", "simplify_law"), "zero": ("smart_add",),
                 "variables": ("substitution_law",)}
    for name in workspace.get(topic, ()):
        require(name not in files, "shadowed a workspace example")
        files[name] = ROOT / "crates/examples/src" / (name + ".rs")

    if topic == "three":
        for name in ("direct", "proofs"):
            require(name not in files, "shadowed a client example")
            files[name] = ROOT / "crates/limit-client/src" / (name + ".rs")

    def display(match):
        name, mode = match.groups()
        path = files[name]
        link = path.name if path.parent == folder else "../../" + str(path.relative_to(ROOT))
        entries.append((path, mode))
        text = path.read_text().rstrip()
        shared = {
            "compose": ("inline", "    pub fn compose"),
            "reverse_reverse": ("calls", "    #[decreases(xs)]\n    pub fn reverse_reverse"),
            "preservation": ("claims", "    #[decreases(term)]\n    pub fn preservation"),
        }
        if topic in shared and name != shared[topic][0]:
            # Helpers are printed once. The actual files remain standalone.
            first_name, marker = shared[topic]
            pos = text.index(marker)
            first = (folder / (first_name + ".rs")).read_text()
            require(text[:pos] == first[:first.index(marker)], "the shared helpers differ")
            text = "\n".join(line[4:] for line in text[pos:].splitlines()[:-1])
        return (f"<!-- sample {name} {mode} -->\n[{path.name}]({link}) · "
                f"**{STATUS[mode]}**\n\n```rust\n{text}\n```\n<!-- /sample -->")

    rendered = SAMPLE.sub(display, original)
    require(sorted(x[0] for x in entries) == sorted(files.values()),
            f"{topic} has missing or repeated examples")
    if update:
        readme.write_text(rendered)
    else:
        require(rendered == original, "stale excerpt, run python3 scripts/styles.py --render")
    return entries


def rustc(path, output):
    run("rustc", "--edition=2024", "--crate-name", "style_" + path.stem, "--crate-type=lib",
        "--emit=metadata", "--extern", "svr_proof=target/debug/libsvr_proof.rlib",
        "-L", "dependency=target/debug/deps", path, "-o", output / (path.stem + ".rmeta"))


def compare_compose(folder):
    def client(name):
        return json.loads((folder / (name + ".jobs.json")).read_text())["plans"][1]

    # Assembling a cut changes internal rule IDs and required roots.
    # Compare the outer judgment and the permissions of its actual call.
    def judgment(plan):
        return {k: v for k, v in plan["claim"].items() if k != "allowed"}

    def body(job):
        claim = dict(job["claim"])
        del claim["name"]
        return claim, job["facts"], job["assigned"]

    base = client("block")
    for name in ("inline", "named", "lemma", "hole"):
        other = client(name)
        require(judgment(base) == judgment(other), "different package contract")
        left, right = base["jobs"][-1], other["jobs"][-1]
        require(left["claim"]["allowed"] == right["claim"]["allowed"] and
                left["assigned"]["steps"][:2] == right["assigned"]["steps"][:2],
                "different public permissions or map specialization")

    lemma = client("lemma")
    require(len(lemma["jobs"]) == len(base["jobs"]) == 3, "missing inner proof")
    for left, right in zip(base["jobs"][:2], lemma["jobs"][:2]):
        require(body(left) == body(right), "extracting the lemma changed the two inner proofs")

    opened = client("hole")
    gap, *rest = opened["jobs"]
    require(rest == base["jobs"][1:] and gap["role"] == "hole" and
            gap["claim"]["target"] == gap["claim"]["hypotheses"][gap["facts"].index("hx")] and
            set(gap["claim"]["allowed"]) <= set(base["jobs"][0]["claim"]["allowed"]),
            "a single premise hole changed other steps, context or permissions")


def compare_replacement(folder, profile):
    frames = []
    plans = []
    for name in ("inline", "named", "hole"):
        program = folder / (name + ".json")
        if name != "hole":
            frozen = ROOT / "proofs/replacement" / program.name
            require(frozen.read_bytes() == program.read_bytes(), "changed installed replacement")
        source = json.loads(program.read_text())
        block = source["programs"][0][2]["restrict"][2]["unpack"][-1]["subproof"]
        # Compare everything except the argument's proof body. In particular
        # keep the contract, its consumer, all spans and generated names.
        block[2] = None
        frames.append(source)
        [plan] = json.loads((folder / (name + ".jobs.json")).read_text())["plans"]
        plans.append(plan)
        external = [x for x in plan["claim"]["allowed"] if not x.startswith("§/")]
        require(external == ["proof.cut", "proof.obtain"] and
                all(not j["claim"]["allowed"] for j in plan["jobs"]),
                "the edit added a dependency")
    require(frames[0] == frames[1] == frames[2], "the surrounding program changed")
    old, new, hole = [p["jobs"] for p in plans]
    require(len(old) == 4 and len(new) == 5 and old[:1] == new[:1] and old[-2:] == new[-2:]
            and plans[0]["assembly"] != plans[1]["assembly"], "wrong composition boundary")
    require(hole[:1] == new[:1] and hole[2:] == new[2:] and hole[1]["role"] == "hole"
            and hole[1]["claim"]["target"] == hole[1]["claim"]["hypotheses"][0]
            and hole[1]["facts"][0] == "ha", "automation changed more than the premise")

    # A receipt for the old source cannot justify this edit. Even the
    # fresh assignment must match each step the author has written.
    old_receipt = folder / "old.answers.json"
    old_receipt.write_text(run(SOLVE, folder / "inline.jobs.json"))
    run(CHECK, "check", folder / "named.json", old_receipt, reject="coverage:")
    filled = json.loads(run(SOLVE, folder / "named.jobs.json"))
    filled["answers"][1][1] = filled["answers"][0][1]
    swapped = folder / "swapped.answers.json"
    swapped.write_text(json.dumps(filled))
    run(CHECK, "check", folder / "named.json", swapped,
        reject="supplied proof differs from authored expression")

    text = (CORPUS / "replacement/named.rs").read_text()
    bad = folder / "bad.rs"
    bad.write_text(text.replace("(a, ht)", "(a, hs)"))
    run(ELAB, profile, bad, reject="unknown local evidence hs")
    for name, edit, reason in [
        ("denied", text.replace("found, first, second", "found, second"),
         "unavailable or ambiguous evidence first"),
        ("ignored", text.replace("second(hs)", "second(first(ha))")
         .replace("= first(ha);", "= ha;"), "target mismatch"),
        ("narrow", text.replace("let ht:", "#[using(second, ha)] let ht:"),
         "unavailable or ambiguous evidence first"),
    ]:
        bad.write_text(edit)
        failed = folder / (name + ".json")
        failed.write_text(run(ELAB, profile, bad))
        direct(failed, reason)
    print("one block after unpack changed, the three outer jobs stayed identical")


def compare_transport(folder):
    frozen = ROOT / "proofs/calculations/endpoints.json"
    require((folder / "chain.json").read_bytes() == frozen.read_bytes(),
            "the kernel fixture and continuous chain have diverged")

    def plan(name):
        [p] = json.loads((folder / (name + ".jobs.json")).read_text())["plans"]
        return p

    term, split, chain, local, hole = map(plan, ("term", "split", "chain", "local", "hole"))
    require((folder / "local.json").read_bytes() == frozen.with_name("branch.json").read_bytes(),
            "edited branch is different from the installed program")
    require(local["jobs"][:12] == chain["jobs"][:12] and len(local["jobs"]) == 20
            and all("/false/" in j["claim"]["name"] for j in local["jobs"][12:])
            and all("excluded" in j["facts"] and "ih" in j["facts"]
                    and "included" not in j["facts"] for j in local["jobs"][12:]),
            "a change to the exclusion proof altered its siblings or binders")
    for p in (term, split, chain, local, hole):
        # The outer assembly cites each line once. An inner hole still
        # has to reconstruct that line, including the author's symm.
        allowed = p["claim"]["allowed"]
        private = ["§/" + j["claim"]["name"].removesuffix("/hole0") for j in p["jobs"]]
        require([a for a in allowed if a.startswith("§/")] == private,
                "the assembly did not cite the original rows")
        require({a for a in allowed if not a.startswith("§/")} ==
                {"List.induction", "Bool.induction", "Eq.trans", "proof.cut"}
                and {**p["claim"], "allowed": []} == {**term["claim"], "allowed": []},
                "different theorem or assembly dependencies")
    require([len(p["jobs"]) for p in (term, split, chain, hole)] == [14, 22, 18, 18],
            "missing branch or comparison")
    for p in (chain, local, hole):
        steps = [s[1][0] for s in p["assembly"]["steps"]]
        require(steps.count("transport") == 5, "lost an endpoint equality")
    [i] = [i for i, (a, b) in enumerate(zip(chain["jobs"], hole["jobs"])) if a != b]
    a, b = chain["jobs"][i], hole["jobs"][i]
    require(a["role"] == "line5" and "/true/" in a["claim"]["name"]
            and b["role"] == "hole" and b["claim"]["name"] == a["claim"]["name"] + "/hole0"
            and b["facts"] == ["total"] and b["claim"]["allowed"] == []
            and b["claim"]["hypotheses"] == [b["claim"]["target"]]
            and b["claim"]["target"] == a["claim"]["hypotheses"][a["facts"].index("total")],
            "the focused hole changed its scope or requested another equality")
    profile = folder / "profile.json"
    mutation("transport", "local", folder, profile, [
        ("Eq::lift(excluded)", "Eq::lift(included)", "unknown local evidence included"),
        ("filter_length_le(keep, tail)", "filter_length_le(keep, xs)",
         "conflicting mathematical parameter"),
    ])
    text = (CORPUS / "transport/local.rs").read_text()
    for name, old, new, why in [
        ("reversed", "=> dropped;", "=> Eq::symm(dropped);", "target mismatch"),
        ("hidden", "_ <= succ(length(tail)) => Nat::le_step(ih);",
         "#[using(Nat::le_step)] _ <= succ(length(tail)) => Nat::le_step(ih);",
         "unavailable or ambiguous evidence ih"),
        ("unused", "let dropped =",
         "assert!(length(rest) == length(rest), Eq::refl(length(xs))); let dropped =",
         "target mismatch"),
    ]:
        require(old in text, "stale branch edit")
        src = folder / (name + ".rs")
        src.write_text(text.replace(old, new))
        changed = folder / (name + ".json")
        changed.write_text(run(ELAB, profile, src))
        direct(changed, why)
    print("changed only Cons / false, reusing 12 goals and checking 8 new ones")


def same_spelling(topic, folder, profile):
    if topic == "variables":
        import variables
        variables.check(folder, profile)
        return
    if topic == "zero":
        import zero
        zero.check(folder, profile)
        return
    if topic == "simplifier":
        import simplifier
        simplifier.check(folder, profile)
        return
    if topic == "recursion":
        import recursion
        recursion.check(folder, profile, rustc)
        return
    if topic == "substitution":
        import substitution
        substitution.check(folder, profile)
        return
    if topic == "environment":
        import environment
        environment.check(folder, profile)
        return
    if topic == "decision":
        import decision
        decision.check(folder, profile)
        return
    if topic == "transport":
        compare_transport(folder)
        return
    if topic == "replacement":
        compare_replacement(folder, profile)
        return
    if topic == "compose":
        compare_compose(folder)
        return
    pairs = {"map": ("named", "roles"), "le_chain": ("rows", "carry"),
             "reverse_reverse": ("rows", "carry"), "eval_subst": ("calls", "forward"),
             "two_steps": ("full", "named")}
    if topic == "preservation":
        from lifting import without_sites

        def canonical(name):
            return without_sites((folder / (name + ".jobs.json")).read_text())

        require(canonical("claims") == canonical("calls") == canonical("compact"),
                "changing call arguments or annotations altered typing evidence")
        opened = canonical("hole")
        known = canonical("block")
        gaps = [(i, k, job) for i, plan in enumerate(opened)
                for k, job in enumerate(plan["jobs"]) if "assigned" not in job]
        require(len(gaps) == 1, "expected one local equality hole inside beta reduction")
        i, k, gap = gaps[0]
        require("/Beta/" in gap["claim"]["name"] and gap["claim"]["target"] ==
                gap["claim"]["hypotheses"][gap["facts"].index("domain_eq")],
                "search did not receive just the domain equality")
        opened[i]["jobs"][k] = known[i]["jobs"][k]
        require(opened == known, "a local hole changed the surrounding obligations")
        return
    if topic == "filter_length_le":
        def assertions(name):
            plans = json.loads((folder / (name + ".jobs.json")).read_text())["plans"]
            roots = [j for j in plans[0]["jobs"] if j["role"] == "assert"]
            for j in roots:
                j.pop("site")
                j["claim"].pop("name")  # two additional lexical let sites
            return roots

        steps = assertions("values")
        require(len(steps) == 2 and assertions("change") == steps == assertions("bounds"),
                "the recovered specializations or evidence differ")
        mutation(topic, "bounds", folder, profile, [
            ("let kept = length(filter(keep, tail))", "let kept = length(tail)",
             "conflicting mathematical parameter"),
        ])
        return
    if topic not in pairs:
        return
    a, b = pairs[topic]
    require((folder / (a + ".json")).read_bytes() == (folder / (b + ".json")).read_bytes(),
            f"{topic} layout changed the complete program")
    text = (CORPUS / topic / (b + ".rs")).read_text()
    require((folder / (a + ".jobs.json")).read_bytes() == (folder / (b + ".jobs.json")).read_bytes(),
            f"{topic} layout changed the obligations")
    if topic == "two_steps":
        return
    if topic == "reverse_reverse":
        for name, old, new, diagnostic in [
            ("circular", "reverse_reverse(tail)", "reverse_reverse(xs)", "decreases:"),
            ("nonfield", "reverse_reverse(tail)", "reverse_reverse(one)", "decreases:"),
            ("wrong_branch", "Cons(x, tail)", "Cons(x, tail) if True", "arm guards"),
        ]:
            require(old in text, "stale recursion mutation")
            src = folder / (name + ".rs")
            src.write_text(text.replace(old, new))
            if name == "wrong_branch":
                run(ELAB, profile, src, reject=diagnostic)
            else:
                prog = folder / (name + ".json")
                prog.write_text(run(ELAB, profile, src))
                run(CHECK, "plan", prog, reject=diagnostic)
        return
    bad = {
        "eval_subst": [("eval_subst(x, ..)", "eval_subst(..)", "keep the decreasing argument outside .."),
                       ("eval_subst(x, ..)", "eval_subst(x, .., ..)", "use one forwarding range"),
                       ("eval_subst(x, ..)", "Expr::subst_var(..)", "only a recursive call"),
                       ("env: fn(Nat) -> Int,", "env: fn(Nat) -> Int, h: proof!(True),",
                        "supply every proof")],
        "map": [("s(a)) {", "a) {", "type mismatch between Prop and A"),
                ("exists!(a: A, r(a))", "exists!(r: A, r(r))", "duplicate binding r"),
                ("let (a, ha) = found;", "let h = step(a, found);", "unknown value a")],
        "le_chain": [("a <= b =>", "_ <= b =>", "no preceding infix endpoint")],
    }
    mutation(topic, b, folder, profile, bad[topic])


def mutation(topic, name, folder, profile, changes):
    text = (CORPUS / topic / (name + ".rs")).read_text()
    for i, (needle, replacement, reason) in enumerate(changes):
        require(needle in text, "stale mutation")
        trial = folder / f"bad_layout_{i}.rs"
        trial.write_text(text.replace(needle, replacement))
        run(ELAB, profile, trial, reject=reason)


def check(topic, entries):
    ref = laws(topic)
    folder = OUT / topic
    folder.mkdir(parents=True, exist_ok=True)
    profile = folder / "profile.json"
    flags = {"trans": ("--without", "Eq.trans"),
             "simplifier": ("--profile", "simplify"),
             "zero": ("--profile", "zero"),
             "variables": ("--profile", "substitution"),
             "substitution": ("--profile", "stlc"),
             "preservation": ("--profile", "stlc")}.get(topic, ())
    timeout = 600 if topic in ("preservation", "substitution", "recursion", "variables") else 180
    profile.write_text(run(CHECK, *flags, "catalog"))
    allowed = [r["id"] for r in json.loads(profile.read_text())["catalog"]["rules"]]
    require("List.append_assoc" not in allowed, "direct append alias")
    if topic == "trans":
        require("Eq.trans" not in allowed, "direct equality alias")
    for path, mode in entries:
        subprocess.run(["rustfmt", "--check", "--edition", "2024", path], check=True, cwd=ROOT)
        if mode == "draft":
            print(topic, path.stem, "draft")
            continue
        rustc(path, folder)
        program = folder / (path.stem + ".json")
        program.write_text(run(ELAB, profile, path))
        actual = json.loads(program.read_text())
        require([p[1] for p in actual["programs"]] == ref, (path, "different public law"))
        rejection = REJECTIONS.get((topic, path.stem))
        require((mode == "rejected") == bool(rejection), "incorrect negative control")
        if rejection:
            run(CHECK, *flags, "plan", program, reject=rejection)
            direct(program, rejection, flags)
            continue
        jobs = folder / (path.stem + ".jobs.json")
        jobs.write_text(run(CHECK, *flags, "plan", program))
        plans = json.loads(jobs.read_text())["plans"]
        require(len(plans) == len(ref), "changed the number of theorems")
        if mode == "legacy":
            import simplifier
            require(topic == "simplifier" and path.stem == "simplification", "unknown implicit example")
            simplifier.legacy(program, jobs, profile)
            continue
        earlier = []
        holes = []
        for decl, plan in zip(ref, plans):
            require(decl["id"] == plan["claim"]["name"], "renamed theorem")
            for j in plan["jobs"]:
                require(set(j["claim"]["allowed"]) <= set(allowed + earlier),
                        "a style extended the verifier's catalog")
                if "assigned" not in j:
                    require(j["role"] == "hole", "implicit solver request")
                    holes.append(j["claim"]["name"])
            earlier.append(decl["id"])
        if mode == "closed":
            require(not holes, "unexpected automation")
            proofs = direct(program, flags=flags, timeout=timeout)
        else:
            require(holes, "missing explicit holes")
            direct(program, "unfilled hole", flags=flags, timeout=timeout)
            receipt = folder / (path.stem + ".answers.json")
            receipt.write_text(run(SOLVE, jobs))
            # A different process loads only the public input and answers.
            result = json.loads(run(CHECK, *flags, "check", program, receipt, timeout=timeout))
            require(result["ok"], "fresh replay failed")
            proofs = result["theorems"]
        require([p["theorem"] for p in proofs] == earlier, "lost an installed declaration")
        if topic == "recursion":
            import recursion
            recursion.same_dependencies(path.stem, proofs)
        if topic == "substitution":
            import substitution
            substitution.check_style(path.stem, proofs[-1])
        if topic == "preservation":
            require({"lambda::substitution", "Step.application", "Tm.induction"} <=
                    set(proofs[-1]["dependencies"]), "lost the typing argument")
        if topic in ("transport", "decision"):
            require(set(proofs[-1]["dependencies"]) == {
                "List.filter_nil", "Nat.le_refl", "List.filter_cons", "List.length_cons",
                "Bool.cases_true", "Nat.succ_le_succ", "Bool.cases_false", "Nat.le_step",
                "Bool.induction", "Eq.trans", "List.induction", "proof.cut"},
                "the filter proofs no longer use the same mathematical dependencies")
        if topic == "variables":
            import variables
            variables.dependencies(path.stem, proofs)
        if topic == "zero":
            import zero
            zero.dependencies(path.stem, proofs)
        if topic == "simplifier":
            import simplifier
            simplifier.dependencies(path.stem, proofs)
        if topic == "environment":
            import environment
            require(set(proofs[-1]["dependencies"]) == environment.DEPS,
                    "the substitution proofs no longer use the same mathematical dependencies")
        if topic == "trans":
            require(not proofs[-1]["dependencies"], "unexpected equality dependency")
        if topic == "reverse_reverse":
            deps = proofs[-1]["dependencies"]
            require("List.induction" in deps and "fundamentals::reverse_append" in deps,
                    "lost induction or the helper")
        print(topic, path.stem, mode, len(holes), "holes", proofs[-1]["required"], "roots")
    same_spelling(topic, folder, profile)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--render", action="store_true", help="refresh code excerpts only")
    parser.add_argument("topics", nargs="*")
    args = parser.parse_args()
    for topic in args.topics or [*REFERENCES, "congruence", "three"]:
        require(topic in REFERENCES or topic in ("congruence", "three"), "unknown corpus problem")
        entries = examples(topic, args.render)
        if args.render:
            continue
        if topic == "three":
            import client_styles
            client_styles.check(entries, rustc)
        elif topic == "congruence":
            import lifting
            lifting.check(entries, rustc)
        else:
            check(topic, entries)


if __name__ == "__main__":
    main()
