//! Select concrete instances using Rust's trait resolver.
use contracts::selectors::{CombineSpec, First, Larger, SelectSpec};

fn main() -> alaya::Result<()> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    if args == ["selectors"] {
        let selectors = serde_json::json!({
            "first": SelectSpec::select::<First>()?,
            "larger": SelectSpec::select::<Larger>()?,
            "combine": CombineSpec::combine::<Larger>()?,
        });
        println!("{}", serde_json::to_string_pretty(&selectors).unwrap());
        return Ok(());
    }
    if args != ["models"] {
        return Err("usage: model-export models|selectors".into());
    }
    let models = serde_json::to_value(model_registry::MODELS).unwrap();
    println!("{}", serde_json::to_string_pretty(&models).unwrap());
    Ok(())
}
