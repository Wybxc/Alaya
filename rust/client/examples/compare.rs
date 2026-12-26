//! Write one claim and four interchangeable proof files per theorem.
use alaya::Result;
use alaya_examples::styles::{STYLES, rows};
use std::{fs, path::PathBuf};

fn main() -> Result<()> {
    let dir = std::env::args_os().nth(1).map(PathBuf::from);
    if let Some(dir) = &dir {
        fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    }
    println!("theorem,{}", STYLES.join(","));
    for row in rows()? {
        let name = row.name;
        let write = |suffix: &str, data: serde_json::Result<Vec<u8>>| -> Result<()> {
            if let Some(dir) = &dir {
                fs::write(
                    dir.join(format!("{name}.{suffix}.json")),
                    data.map_err(|e| e.to_string())?,
                )
                .map_err(|e| e.to_string())?;
            }
            Ok(())
        };
        write("claim", serde_json::to_vec_pretty(&row.claim))?;
        print!("{name}");
        for (style, cert) in STYLES.iter().zip(row.proofs) {
            write(style, serde_json::to_vec(&cert))?;
            print!(",{}", cert.steps.len());
        }
        println!();
    }
    Ok(())
}
