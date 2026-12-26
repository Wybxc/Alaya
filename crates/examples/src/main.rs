use std::{env, fs};
use svr_examples::fundamentals;
use svr_proof::Profile;

fn main() -> Result<(), String> {
    let arg = env::args().nth(1).ok_or("expected the Lean profile")?;
    let raw = fs::read_to_string(arg).map_err(|e| e.to_string())?;
    let profile: Profile = serde_json::from_str(&raw).map_err(|e| e.to_string())?;
    let book = fundamentals::BOOK.lower(&profile, &[])?;
    println!(
        "{}",
        serde_json::to_string(&book).map_err(|e| e.to_string())?
    );
    Ok(())
}
