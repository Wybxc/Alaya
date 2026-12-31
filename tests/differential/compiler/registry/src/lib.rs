//! Fixed model inputs for the compiler/serializer comparison.
#![forbid(unsafe_code)]

use alaya::spec::{Declaration, owned, value};
pub mod expression;
use expression::Expr;
use serde::Serialize;

/// Keep the Rust input type for each registry field even when distinct
/// types have the same mathematical sort. No executable input is stored.
#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Registry<'a> {
    integer: Declaration<i64>,
    index: Declaration<usize>,
    boxed: Declaration<Box<Expr>>,
    tree: Declaration<Expr>,
    word: Declaration<i32>,
    small: Declaration<u16>,
    pair: Declaration<(i32, i32)>,
    field_loan: Declaration<&'a mut i32>,
    pair_loan: Declaration<&'a mut (i32, i32)>,
}

/// Both the compiler and the independent serializer consume this value.
pub const MODELS: Registry<'static> = Registry {
    integer: value(),
    index: value(),
    boxed: owned(),
    tree: value(),
    word: value(),
    small: value(),
    pair: value(),
    field_loan: owned(),
    pair_loan: owned(),
};
