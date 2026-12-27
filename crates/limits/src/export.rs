use alaya::language::Requests;
use std::{env, fs};
use svr_limits::verification::{Bounds, export};

fn main() -> Result<(), String> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    let read = |p: &str| fs::read_to_string(p).map_err(|e| e.to_string());
    match args.as_slice() {
        [action, profile, interface, book] if action == "export" => {
            let p = serde_json::from_str(&read(profile)?).map_err(|e| e.to_string())?;
            let (api, body) = export(p)?;
            fs::write(
                interface,
                serde_json::to_vec(&api).map_err(|e| e.to_string())?,
            )
            .map_err(|e| e.to_string())?;
            fs::write(book, serde_json::to_vec(&body).map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())?;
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
                "limits-export export PROFILE PUBLIC BOOK | solve JOBS | cached JOBS STORE REPORT"
                    .into(),
            );
        }
    }
    Ok(())
}
