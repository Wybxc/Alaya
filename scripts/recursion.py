"""Where an induction hypothesis is available and which arguments justify it."""
import json

from expressions import CHECK, ROOT, run
from lifting import normalized_plans, without_sites
from witness import ELAB, direct, require

SOURCE = ROOT / "corpus/recursion"
FROZEN = ROOT / "proofs/recursion"
COMMON = {"Eq.trans", "List.induction", "proof.cut", "List.cons_append", "List.nil_append"}
REV = {"List.reverse_nil", "List.reverse_cons"}


def paired(left, right):
    require(len(left) == len(right), "different number of entries")
    return zip(left, right)


def same_dependencies(style, checked):
    counts = [8, 10, 11] if style == "named" else [9, 11, 12]
    expected = [COMMON, COMMON | REV | {"List.append_nil", "structural::append_assoc"},
                COMMON | REV | {"structural::reverse_append"}]
    require([p["required"] for p in checked] == counts, "missing edges or induction results")
    for p, deps in paired(checked, expected):
        require(set(p["dependencies"]) == deps, ("changed the library argument", style, p))


def invocations(node):
    if isinstance(node, list):
        for child in node:
            yield from invocations(child)
    elif isinstance(node, dict):
        if "invoke" in node:
            yield node["invoke"]
        for child in node.values():
            yield from invocations(child)


def comparisons(folder):
    require((folder / "at_use.json").read_bytes() == (FROZEN / "at_use.json").read_bytes(),
            "installed recursive calculation differs from the staged source")

    def plans(name):
        return without_sites((folder / (name + ".jobs.json")).read_text())

    explicit = plans("at_use")
    for style in ["named", "block", "at_use", "hole"]:
        program = json.loads((folder / (style + ".json")).read_text())
        for decl, plan in paired(program["programs"], plans(style)):
            own = decl[1]["id"]
            calls = list(invocations(decl[2]))
            require(len(calls) == 1 and calls[0][2][0] == own,
                    "lost, duplicated or redirected the selected invocation")
            require(own not in plan["claim"]["allowed"], "recursive global rule")
            require(all(own not in j["claim"]["allowed"] for j in plan["jobs"]),
                    "an induction leaf received its final theorem")
            for cert in [plan["assembly"], *(j["assigned"] for j in plan["jobs"] if "assigned" in j)]:
                require(all(r[0] != "fact" or r[1] != own for _, r in cert["steps"]),
                        "a global recursion shortcut entered the certificate")
            if style in ("at_use", "hole"):
                [private] = [j for j in plan["jobs"] if "§induction" in j["facts"]]
                require(private["facts"] == ["§induction"] and not private["claim"]["allowed"]
                        and private["assigned"]["steps"] == [[0, ["hyp", 0]]],
                        "the local result must prove just its private postcondition")
    changed = []
    for old, new in paired(explicit, plans("hole")):
        require(old["claim"] == new["claim"] and old["assembly"] == new["assembly"],
                "an automation request changed the outer proof")
        changed.extend((a, b) for a, b in paired(old["jobs"], new["jobs"]) if a != b)
    [(closed, opened)] = changed
    before, after = dict(closed["claim"]), dict(opened["claim"])
    require(after.pop("name") == before.pop("name") + "/hole0" and
            set(after.pop("allowed")) <= set(before.pop("allowed")) and before == after
            and opened["role"] == "hole" and closed["facts"] == opened["facts"],
            "the singleton calculation changed more than one reason")


def check(folder, profile, stage):
    comparisons(folder)
    controls = SOURCE / "controls"

    def lower(name, text, reject=None):
        src = folder / (name + ".rs")
        src.write_text(text)
        data = run(ELAB, profile, src, reject=reject)
        if not reject:
            program = src.with_suffix(".json")
            program.write_text(data)
            return program

    def installed(name, ir):
        require(ir.read_bytes() == (FROZEN / ir.name).read_bytes(), "stale control " + name)

    for name in ("closure", "lemma", "package"):
        path = controls / (name + ".rs")
        run("rustfmt", "--check", "--edition", "2024", path)
        require("```rust\n" + path.read_text() + "```" in (SOURCE / "README.md").read_text(),
                "stale control excerpt " + name)
        stage(path, folder)
        source = lower(name, path.read_text())
        installed(name, source)
        [p] = direct(source)
        require(p["required"] == 5, "lost a captured proof or premise")
        [plan] = normalized_plans(source)
        jobs = plan["jobs"]
        [pre] = [j for j in jobs if j["role"] == "pre0"]
        [post] = [j for j in jobs if "§induction" in j["facts"]]
        require(not post["claim"]["allowed"] and post["facts"] == ["§induction"],
                "the private result escaped or gained permissions")
        if name == "package":
            require(post["role"] == "return" and "proof.obtain" in p["dependencies"]
                    and pre["facts"] == ["found"] and jobs[-1]["facts"] == ["next", "found"],
                    "logical package was projected or the result escaped")
        else:
            require(pre["facts"] == ["hq", "hp"] and "hq" not in jobs[-1]["facts"],
                    "a proof binder leaked")

    def edit(name, text, replacement):
        src = (controls / (name + ".rs")).read_text()
        require(src.count(text) == 1, "stale recursive mutation " + text)
        return src.replace(text, replacement)

    def under(call):
        return edit("closure", "reuse(tail, q, hq)", call)

    circular = lower("circular", under("reuse(xs, q, hq)"))
    installed("circular", circular)
    run(CHECK, "plan", circular, reject="decreases: higher::reuse")
    direct(circular, "decreases: higher::reuse")
    lower("escape", edit("closure", "each(p, hp)", "each(p, hq)"), "unknown local evidence hq")
    lower("bare", edit("closure", "|q, hq| reuse(tail, q, hq)", "reuse"),
          "cannot pass a recursive reference")
    lower("partial", under("reuse(tail, q)"), "ambiguous or missing arguments")
    lower("guess", under("reuse(hq)"), "unresolved mathematical parameter")
    lower("project", edit("package", "                next\n", "                (next, found)\n"),
          "unknown value next")
    direct(lower("hidden", edit("package", "let next =", "#[using()] let next =")),
           "unavailable or ambiguous evidence found")
    direct(lower("wrong", under("reuse(tail, q, hp)")), "pre0 / conclusion: target mismatch")
    direct(lower("open", under("reuse(tail, q, auto())")), "pre0/hole0: unfilled hole")
    # The given hq determines q. Neither this nor forwarding a mathematical
    # parameter changes an instruction, a permission or an obligation.
    for name, newer in [
            ("closure", under("reuse(tail, infer(), hq)")),
            ("package", edit("package", "carry(tail, r, found)", "carry(tail, .., found)")),
    ]:
        other = lower("short_" + name, newer)
        require(normalized_plans(FROZEN / (name + ".json")) == normalized_plans(other),
                "argument recovery changed " + name)
        direct(other)
    print("checked scoped recursion under proofs, local lemmas and packages")
