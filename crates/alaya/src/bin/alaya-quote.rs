use alaya::language::{Requests, parse_proofs, print_proofs};
use std::{env, fs};

fn main() -> Result<(), String> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    let [mode, jobs, file] = args.as_slice() else {
        return Err("usage: alaya-quote print JOBS EXPRESSIONS | parse JOBS SOURCE.rs".into());
    };
    let requests = Requests::decode(&fs::read_to_string(jobs).map_err(|e| e.to_string())?)?;
    let data = fs::read_to_string(file).map_err(|e| e.to_string())?;
    let result = match mode.as_str() {
        "print" => print_proofs(&requests, &data),
        "parse" => parse_proofs(&requests, &data),
        _ => return Err("expected print or parse".into()),
    }?;
    print!("{result}");
    Ok(())
}
