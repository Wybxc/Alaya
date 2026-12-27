//! Select concrete instances using Rust's trait resolver.
use svr_runtime::simplifier::Expr;
use svr_spec::selectors::{CombineSpec, First, Larger, SelectSpec};
use svr_spec::{owned, value};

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
        return Err("usage: svr-spec models|selectors".into());
    }
    let models = serde_json::json!({
        "integer": value::<i64>(),
        "index": value::<usize>(),
        "boxed": owned::<Box<Expr>>(),
        "tree": value::<Expr>(),
        "word": value::<i32>(),
        "pair": value::<(i32, i32)>(),
        "fieldLoan": owned::<&mut i32>(),
        "pairLoan": owned::<&mut (i32, i32)>(),
    });
    println!("{}", serde_json::to_string_pretty(&models).unwrap());
    Ok(())
}
