use alaya::language::{Interface, InterfaceExt, Profile, Requests, elaborate};
use limit_tools::Bounds;
use std::{env, fs};

fn main() -> Result<(), String> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    let read = |p: &str| fs::read_to_string(p).map_err(|e| e.to_string());
    match args.as_slice() {
        [action, profile, interface, module] if action == "lower" => {
            let mut p: Profile =
                serde_json::from_str(&read(profile)?).map_err(|e| e.to_string())?;
            let api: Interface =
                serde_json::from_str(&read(interface)?).map_err(|e| e.to_string())?;
            let laws = api.import(&mut p)?;
            let body = elaborate(&read(module)?, &p, &laws)?;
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
                "limits-client lower PROFILE PUBLIC MODULE | solve JOBS | cached JOBS STORE REPORT"
                    .into(),
            );
        }
    }
    Ok(())
}
