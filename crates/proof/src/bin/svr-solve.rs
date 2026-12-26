use std::{env, fs};
use svr_proof::{DefaultSolver, Requests};

fn main() -> Result<(), String> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    let [file] = args.as_slice() else {
        return Err("usage: svr-solve JOBS".into());
    };
    let req = Requests::decode(&fs::read_to_string(file).map_err(|e| e.to_string())?)?;
    let evidence = req.solve(&DefaultSolver)?;
    println!(
        "{}",
        serde_json::to_string(&evidence).map_err(|e| e.to_string())?
    );
    Ok(())
}
