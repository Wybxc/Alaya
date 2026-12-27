use alaya::language::{DefaultSolver, Requests};
use std::{env, fs};

fn main() -> Result<(), String> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    let (file, no_search) = match args.as_slice() {
        [file] => (file, false),
        [flag, file] if flag == "--no-search" => (file, true),
        _ => return Err("usage: alaya-solve [--no-search] JOBS".into()),
    };
    let req = Requests::decode(&fs::read_to_string(file).map_err(|e| e.to_string())?)?;
    let evidence = if no_search {
        req.close()?
    } else {
        req.solve(&DefaultSolver)?
    };
    println!(
        "{}",
        serde_json::to_string(&evidence).map_err(|e| e.to_string())?
    );
    Ok(())
}
