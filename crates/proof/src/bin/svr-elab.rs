use std::{env, fs};
use svr_proof::{Profile, elaborate};
fn main() -> Result<(), String> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    let [catalog, file] = args.as_slice() else {
        return Err("usage: svr-elab CATALOG BOOK.rs".into());
    };
    let read = |p: &str| fs::read_to_string(p).map_err(|e| e.to_string());
    let profile: Profile = serde_json::from_str(&read(catalog)?).map_err(|e| e.to_string())?;
    let book = elaborate(&read(file)?, &profile, &[]).map_err(|e| format!("{file}:{e}"))?;
    println!(
        "{}",
        serde_json::to_string(&book).map_err(|e| e.to_string())?
    );
    Ok(())
}
