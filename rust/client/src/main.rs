use alaya::{Catalog, Certificate, Claim, Result, Ty};
use alaya_examples::{arithmetic, context, lists};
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
    for (key, ty) in [("even", Ty::nat()), ("integer", Ty::int())] {
        let claim = arithmetic::double_even(ty);
        let proof = arithmetic::prove_even(&claim)?;
        write(dir, key, (claim, proof))?;
    }
    write(dir, "witness", context::witness(&db)?)?;
    write(dir, "nested", context::nested(&db)?)?;
    write(dir, "list-nat", lists::by_library(&db, Ty::nat())?)?;
    write(dir, "list-bool", lists::by_library(&db, Ty::bool())?)?;
    write(dir, "induction", lists::by_induction(&db)?)
}
