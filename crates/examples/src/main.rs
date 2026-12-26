use std::{env, fs};
use svr_examples::{
    addition, calculations, composition, evidence, functions, fundamentals, induction, nesting,
    simplification, simplify_law, structural, substitution, transport, typing, witness,
};
use svr_proof::Profile;

fn main() -> Result<(), String> {
    let arg = env::args().nth(1).ok_or("expected the Lean profile")?;
    let raw = fs::read_to_string(arg).map_err(|e| e.to_string())?;
    let profile: Profile = serde_json::from_str(&raw).map_err(|e| e.to_string())?;
    let src = match env::args().nth(2).as_deref() {
        None | Some("fundamentals") => fundamentals::BOOK,
        Some("simplification") => simplification::BOOK,
        Some("substitution_law") => substitution::BOOK,
        Some("smart_add") => addition::BOOK,
        Some("simplify_law") => simplify_law::BOOK,
        Some("evidence") => evidence::BOOK,
        Some("composition") => composition::BOOK,
        Some("functions") => functions::BOOK,
        Some("calculations") => calculations::BOOK,
        Some("structural") => structural::BOOK,
        Some("induction") => induction::BOOK,
        Some("nesting") => nesting::BOOK,
        Some("typing") => typing::BOOK,
        Some("transport") => transport::BOOK,
        Some("witness") => witness::BOOK,
        _ => {
            return Err(
                "expected fundamentals, evidence, witness, composition, functions, calculations, structural, induction, nesting, typing, transport, simplification, smart_add, simplify_law or substitution_law"
                    .to_string(),
            );
        }
    };
    let book = src.lower(&profile, &[])?;
    println!(
        "{}",
        serde_json::to_string(&book).map_err(|e| e.to_string())?
    );
    Ok(())
}
