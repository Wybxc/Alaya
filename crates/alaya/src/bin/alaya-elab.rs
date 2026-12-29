use alaya::language::{Interface, InterfaceExt, Profile, elaborate};
use std::{env, fs};
fn main() -> Result<(), String> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    let (catalog, file, api) = match args.as_slice() {
        [catalog, file] => (catalog, file, None),
        [catalog, file, flag, interface] if flag == "--api" => (catalog, file, Some(interface)),
        _ => return Err("usage: alaya-elab CATALOG BOOK.rs [--api HEADER]".into()),
    };
    let read = |p: &str| fs::read_to_string(p).map_err(|e| e.to_string());
    let mut profile: Profile = serde_json::from_str(&read(catalog)?).map_err(|e| e.to_string())?;
    let imports = match api {
        None => Vec::new(),
        Some(file) => {
            let interface: Interface =
                serde_json::from_str(&read(file)?).map_err(|e| e.to_string())?;
            interface.import(&mut profile)?
        }
    };
    let book = elaborate(&read(file)?, &profile, &imports).map_err(|e| format!("{file}:{e}"))?;
    println!(
        "{}",
        serde_json::to_string(&book).map_err(|e| e.to_string())?
    );
    Ok(())
}
