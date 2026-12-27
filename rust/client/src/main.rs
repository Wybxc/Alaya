use alaya::{Catalog, Certificate, Claim, Result, Ty, prove};
use alaya_examples::{arithmetic, collections, context, expressions, lists, simplifier, surface};
use std::{fs, path::Path};

fn write(dir: &Path, key: &str, (claim, proof): (Claim, Certificate)) -> Result<()> {
    let file = |ext: &str| dir.join(format!("{key}.{ext}.json"));
    let c = serde_json::to_vec_pretty(&claim).map_err(|e| e.to_string())?;
    let p = serde_json::to_vec(&proof).map_err(|e| e.to_string())?;
    fs::write(file("claim"), c).map_err(|e| e.to_string())?;
    fs::write(file("proof"), p).map_err(|e| e.to_string())
}

fn main() -> Result<()> {
    let dir = std::env::args_os()
        .nth(1)
        .ok_or("usage: alaya-examples OUTPUT_DIR")?;
    let dir = Path::new(&dir);
    fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    let db = Catalog::standard();
    write(dir, "simplify-sound", expressions::simplification()?)?;
    write(dir, "eval-subst", expressions::substitution()?)?;
    for (key, ty) in [("even", Ty::nat()), ("integer", Ty::int())] {
        let claim = arithmetic::double_even(ty);
        let proof = arithmetic::prove_even(&claim)?;
        write(dir, key, (claim, proof))?;
    }
    let map = Claim::from(surface::map_comp()?).using(&[
        "List.induction",
        "List.map_nil",
        "List.map_cons",
    ]);
    let proof = prove(&db, &map, alaya_examples::styles::composition_tactic)?;
    write(dir, "map-comp", (map, proof))?;
    write(dir, "reverse", collections::involution(&db)?)?;
    write(dir, "filter", collections::filter_bound(&db)?)?;
    write(dir, "witness", context::witness(&db)?)?;
    write(dir, "obtain", context::obtain(&db)?)?;
    write(dir, "nested", context::nested(&db)?)?;
    for (key, input, expected) in simplifier::examples() {
        let claim = simplifier::equivalent(&input, &expected);
        let output = simplifier::simplify(input);
        if output != expected {
            return Err(format!("{key}: unexpected result"));
        }
        let proof = simplifier::certify(&db, &claim)?;
        write(dir, key, (claim, proof))?;
    }
    write(dir, "under-lambda", simplifier::under_lambda(&db)?)?;
    write(dir, "list-nat", lists::by_library(&db, Ty::nat())?)?;
    write(dir, "list-bool", lists::by_library(&db, Ty::bool())?)?;
    write(dir, "induction", lists::by_induction(&db)?)
}
