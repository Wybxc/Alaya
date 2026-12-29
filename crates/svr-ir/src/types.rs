//! Products are flattened by the adapter. Decimal strings preserve
//! signed and unsigned source widths without a JSON number conversion.
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Range(pub String, pub String);

pub fn bin<T, R>(op: fn(Box<T>, Box<T>) -> R, a: T, b: T) -> R {
    op(Box::new(a), Box::new(b))
}

pub fn scalar<T>(values: Vec<T>) -> Result<T, String> {
    let [v] = <[T; 1]>::try_from(values).map_err(|_| "expected one scalar operand")?;
    Ok(v)
}
