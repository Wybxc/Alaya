use alaya::language::{Interface, Profile, Requests};
use limit_tools::Bounds;
use std::{env, fs};

#[path = "../../../../../examples/limit-client/src/direct.rs"]
mod direct;

fn main() -> Result<(), String> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    let read = |p: &str| fs::read_to_string(p).map_err(|e| e.to_string());
    match args.as_slice() {
        [action, profile, interface] if action == "lower" || action == "lower-explicit" => {
            let mut p: Profile =
                serde_json::from_str(&read(profile)?).map_err(|e| e.to_string())?;
            let api: Interface =
                serde_json::from_str(&read(interface)?).map_err(|e| e.to_string())?;
            let laws = api.import(&mut p)?;
            let body = if action == "lower-explicit" {
                direct::consumer_laws::BOOK.lower(&p, &laws)?
            } else {
                limit_client::consumer_laws::BOOK.lower(&p, &laws)?
            };
            println!(
                "{}",
                serde_json::to_string(&body).map_err(|e| e.to_string())?
            );
        }
        [action, path] if action == "solve" => {
            let req = Requests::decode(&read(path)?)?;
            println!(
                "{}",
                serde_json::to_string(&req.solve(&Bounds)?).map_err(|e| e.to_string())?
            );
        }
        [action, path, store, report] if action == "cached" => {
            let evidence = alaya::language::cached_search(
                &Bounds,
                &read(path)?,
                store.as_ref(),
                report.as_ref(),
            )?;
            println!(
                "{}",
                serde_json::to_string(&evidence).map_err(|e| e.to_string())?
            );
        }
        _ => {
            return Err(
                "limits-client (lower|lower-explicit) PROFILE PUBLIC | solve JOBS | cached JOBS STORE REPORT".into(),
            );
        }
    }
    Ok(())
}
