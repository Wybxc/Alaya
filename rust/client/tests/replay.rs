//! Run the proof producer to completion, then launch a new Lean process for
//! every check. Only the two data files cross the process boundary.
use alaya::{Catalog, Certificate, Claim, Term, Ty};
use alaya_examples::lists;
use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::OnceLock,
};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap()
}
fn read(path: impl AsRef<Path>) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

// Resolve the project's pinned Lean once before leaving the checkout. In
// particular, don't assume that elan has a global default toolchain.
fn sysroot() -> &'static str {
    static PREFIX: OnceLock<String> = OnceLock::new();
    PREFIX.get_or_init(|| {
        let out = Command::new("lean")
            .current_dir(root())
            .arg("--print-prefix")
            .output()
            .unwrap();
        assert!(out.status.success());
        String::from_utf8(out.stdout).unwrap().trim().to_owned()
    })
}

fn check(claim: &Value, proof: &Value, dir: &Path) -> Value {
    check_with(&[], claim, proof, dir)
}

fn check_with(profile: &[&str], claim: &Value, proof: &Value, dir: &Path) -> Value {
    fs::write(dir.join("claim.json"), serde_json::to_vec(claim).unwrap()).unwrap();
    fs::write(dir.join("proof.json"), serde_json::to_vec(proof).unwrap()).unwrap();
    let out = Command::new(root().join(".lake/build/bin/alaya-check"))
        .env("LEAN_SYSROOT", sysroot())
        .env("PATH", dir) // No Rust program or build tool on the checker's search path.
        .env("LEAN_PATH", root().join(".lake/build/lib/lean"))
        .current_dir(dir)
        .args(profile)
        .args(["claim.json", "proof.json"])
        .output()
        .unwrap();
    let reply: Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|_| {
        panic!(
            "no structured result: {}",
            String::from_utf8_lossy(&out.stderr)
        )
    });
    assert_eq!(
        out.status.success(),
        reply["ok"].as_bool().unwrap(),
        "{reply}"
    );
    reply
}

#[test]
fn replay_from_data_files() {
    assert!(
        Command::new("lake")
            .current_dir(root())
            .args(["build", "alaya-check"])
            .status()
            .unwrap()
            .success()
    );
    let catalog = Command::new(root().join(".lake/build/bin/alaya-check"))
        .arg("catalog")
        .output()
        .unwrap();
    assert!(catalog.status.success());
    let db = Catalog::decode(std::str::from_utf8(&catalog.stdout).unwrap()).unwrap();
    assert_eq!(
        serde_json::to_value(db).unwrap(),
        serde_json::to_value(Catalog::standard()).unwrap()
    );

    let custom = Command::new(root().join(".lake/build/bin/alaya-check"))
        .args(["--expressions", "catalog"])
        .output()
        .unwrap();
    assert!(custom.status.success());
    let catalog: Value = serde_json::from_slice(&custom.stdout).unwrap();
    assert_eq!(catalog, json!(alaya_examples::expressions::catalog()));

    let base = std::env::temp_dir().join(format!("alaya-replay-{}", std::process::id()));
    let producer = base.join("proposals");
    let verifier = base.join("isolated");
    fs::create_dir_all(&verifier).unwrap();
    let executable = base.join("produce");
    fs::copy(env!("CARGO_BIN_EXE_alaya-examples"), &executable).unwrap();
    assert!(
        Command::new(&executable)
            .arg(&producer)
            .status()
            .unwrap()
            .success()
    );
    fs::remove_file(executable).unwrap();
    let claim = |s: &str| read(producer.join(format!("{s}.claim.json")));
    let proof = |s: &str| read(producer.join(format!("{s}.proof.json")));
    for name in [
        "even",
        "integer",
        "addition",
        "product",
        "under-lambda",
        "witness",
        "obtain",
        "tactic-loop",
        "nested",
        "list-nat",
        "list-bool",
        "le-chain",
        "upper-bound",
        "larger",
        "map-comp",
        "reverse",
        "filter",
        "surface-even",
        "surface-program",
        "surface-have",
        "surface-calc",
        "induction",
        "declarative",
        "tactic",
        "program",
    ] {
        let request = claim(name);
        let parsed = Claim::decode(&request.to_string()).unwrap();
        assert_eq!(json!(parsed), request);
        let data = proof(name);
        let decoded = Certificate::decode(&data.to_string()).unwrap();
        assert_eq!(serde_json::to_value(&decoded).unwrap(), data);
        let result = check(&claim(name), &data, &verifier);
        assert_eq!(result["ok"], true, "{name}: {result}");
        assert_eq!(
            result["dependencies"],
            json!(decoded.dependencies().unwrap())
        );
        if matches!(
            name,
            "induction"
                | "declarative"
                | "tactic"
                | "program"
                | "surface-program"
                | "surface-have"
                | "surface-calc"
        ) {
            assert_eq!(claim(name), claim("induction"));
            assert_eq!(
                result["dependencies"],
                json!(["List.cons_append", "List.induction", "List.nil_append"])
            );
        }
    }
    for name in ["simplify-sound", "eval-subst"] {
        let c = claim(name);
        let p = proof(name);
        let ok = check_with(&["--expressions"], &c, &p, &verifier);
        assert_eq!(ok["ok"], true, "{ok}");
        assert_eq!(
            ok["dependencies"],
            json!(
                Certificate::decode(&p.to_string())
                    .unwrap()
                    .dependencies()
                    .unwrap()
            )
        );
        // The certificate cannot select or install an alternative library.
        assert_eq!(check(&c, &p, &verifier)["phase"], "claim");
    }

    // Each row has a single independently fixed claim. No proof style
    // may alter its definitions, context, target or permission list.
    use alaya_examples::styles::{STYLES, rows};
    let comparison = rows().unwrap();
    assert_eq!(comparison.len(), 7);
    for row in comparison {
        let (file, profile): (_, &[&str]) = match row.name {
            "double_is_even" => ("integer", &[]),
            "append_assoc" => ("induction", &[]),
            "map_comp" => ("map-comp", &[]),
            "reverse_reverse" => ("reverse", &[]),
            "filter_length_le" => ("filter", &[]),
            "simplify_sound" => ("simplify-sound", &["--expressions"]),
            "eval_subst" => ("eval-subst", &["--expressions"]),
            name => panic!("unexpected comparison row {name}"),
        };
        let fixed = claim(file);
        assert_eq!(json!(row.claim), fixed);
        for (style, proof) in STYLES.iter().zip(row.proofs) {
            let reply = check_with(profile, &fixed, &json!(proof), &verifier);
            assert_eq!(reply["ok"], true, "{} {style}: {reply}", row.name);
            assert_eq!(reply["dependencies"], json!(proof.dependencies().unwrap()));
        }
    }

    // Freeze the client's intended problem before inspecting the proposal.
    for (name, input, expected) in alaya_examples::simplifier::examples() {
        let expected = alaya_examples::simplifier::equivalent(&input, &expected);
        let original = serde_json::to_value(expected).unwrap();
        assert_eq!(original, claim(name));
        let mut flipped = proof(name);
        assert_eq!(flipped["steps"][2][1][0], "rewrite");
        flipped["steps"][2][1][2] = json!("backward");
        let err = check(&original, &flipped, &verifier);
        assert_eq!(err["step"], 2, "{err}");
        assert!(err["message"].as_str().unwrap().contains("direction"));
        let mut forged = proof(name);
        forged["steps"][2][1][5] = json!(Term::int(0));
        let err = check(&original, &forged, &verifier);
        assert_eq!(err["step"], 2, "{err}");
        assert!(err["message"].as_str().unwrap().contains("wrong output"));
        let mut missing = proof(name);
        missing["steps"][2][1][1] = json!(99999);
        let err = check(&original, &missing, &verifier);
        assert_eq!(err["step"], 2, "{err}");
        assert!(err["message"].as_str().unwrap().contains("reference"));
    }

    // A correct proof of x + 0 = x cannot be reused for x + 0 = 0.
    // The latter already fails at the constant environment 1.
    use alaya_examples::simplifier::{Expr, certify, equivalent};
    let x = Expr::Var(0);
    let input = Expr::Add(Box::new(x.clone()), Box::new(Expr::Const(0)));
    let right = equivalent(&input, &x);
    let cert = certify(&Catalog::standard(), &right).unwrap();
    let wrong = equivalent(&input, &Expr::Const(0));
    assert_eq!(check(&json!(right), &json!(cert), &verifier)["ok"], true);
    assert_eq!(
        check(&json!(wrong), &json!(cert), &verifier)["phase"],
        "conclusion"
    );

    let mut future = claim("even");
    future["format"] = json!("alaya/claim/42");
    assert!(Claim::decode(&future.to_string()).is_err());
    assert_eq!(check(&future, &proof("even"), &verifier)["phase"], "claim");

    let mut target = claim("even");
    target["target"] = json!(Term::symbol("True"));
    let bad = check(&target, &proof("even"), &verifier);
    assert_eq!(bad["phase"], "conclusion", "{bad}");

    // Changing the definition while keeping its ID and type invalidates this proof.
    let mut revised = claim("even");
    revised["definitions"][0]["body"] = json!(Term::symbol("True"));
    let result = check(&revised, &proof("even"), &verifier);
    assert_eq!(result["step"], 2, "{result}");

    // Opacity suppresses automatic expansion. A named unfold instruction
    // still checks the body, as in Library.unfoldCall with explicit := true.
    let mut opaque = claim("even");
    opaque["definitions"][0]["transparency"] = json!("opaque");
    assert_eq!(check(&opaque, &proof("even"), &verifier)["ok"], true);

    // The proof goal is true, but direct reuse is outside the permitted dependencies.
    let inductive = claim("induction");
    assert_eq!(inductive["target"], json!(lists::statement(&Ty::Param(0))));
    let mut forbidden = proof("list-nat");
    forbidden["steps"][0][1][2] = json!([Ty::Param(0)]);
    let denied = check(&inductive, &forbidden, &verifier);
    assert_eq!(denied["step"], 0, "{denied}");
    assert!(denied["message"].as_str().unwrap().contains("not allowed"));
    let mut missing = inductive.clone();
    missing["allowed"] = json!(["List.nil_append", "List.cons_append"]);
    let denied = check(&missing, &proof("induction"), &verifier);
    assert_eq!(denied["step"], 0, "{denied}");

    let mut incomplete = proof("even");
    incomplete["steps"][1] = json!([1, ["witness", ["const", "True", []], ["var", 0]]]);
    let denied = check(&claim("even"), &incomplete, &verifier);
    assert_eq!(denied["phase"], "protocol");
    assert_eq!(denied["step"], 1);
    let mut cycle = proof("even");
    cycle["steps"][0] = json!([1, ["symm", 0]]);
    let denied = check(&claim("even"), &cycle, &verifier);
    assert_eq!(denied["phase"], "step");
    assert_eq!(denied["step"], 0);
    let mut changed = proof("list-nat");
    changed["allowed"] = json!(["List.append_assoc"]);
    assert_eq!(
        check(&claim("list-nat"), &changed, &verifier)["phase"],
        "protocol"
    );
    changed["format"] = json!("alaya/certificate/42");
    assert_eq!(
        check(&claim("list-nat"), &changed, &verifier)["phase"],
        "protocol"
    );
    fs::remove_dir_all(base).unwrap();
}

#[test]
fn rust_and_lean_share_inputs() {
    let fixtures = root().join("AlayaTest/fixtures");
    let db = Catalog::standard();
    for p in fs::read_dir(&fixtures).unwrap() {
        let input = fs::read_to_string(p.unwrap().path()).unwrap();
        let (n, t) = Term::decode(&input).unwrap();
        assert_eq!(t.encode(n).unwrap(), input.trim());
    }
    let raw = |name: &str| {
        Term::decode(&fs::read_to_string(fixtures.join(name)).unwrap())
            .unwrap()
            .1
    };
    assert_eq!(lists::statement(&Ty::Param(0)), raw("assoc.json"));
    use alaya_examples::{arithmetic, surface};
    let assoc = surface::assoc_statement().unwrap();
    assert_eq!(assoc.params, 1);
    assert_eq!(assoc.statement, raw("assoc.json"));
    assert_eq!(surface::even().unwrap(), arithmetic::even(Ty::int()));
    assert_eq!(
        surface::naturals::even().unwrap(),
        arithmetic::even(Ty::nat())
    );
    assert_eq!(
        surface::naturals::double_is_even().unwrap().statement,
        arithmetic::double_even(Ty::nat()).target
    );
    let sample = raw("map.json");
    assert_eq!(surface::mapped().unwrap().body, sample);
    assert_eq!(db.infer(0, &[], &sample).unwrap(), Ty::list(Ty::bool()));
    assert!(db.infer(0, &[], &raw("bad-map.json")).is_err());
    let f = alaya_examples::arithmetic::even(Ty::nat());
    assert_eq!(Term::lam(Ty::nat(), f.body), raw("even.json"));
}
