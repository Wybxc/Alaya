//! Products are flattened by the adapter. Decimal strings preserve
//! signed and unsigned source widths without a JSON number conversion.
use alaya_ir::Definition;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Range(pub String, pub String);

alaya_ir::tagged! {
    /// The algebra shared by MIR operands, clauses and inline proofs.
    /// Logic carries a compiler reference until its declaration is resolved.
    pub enum Expr {
        "int" => Int(value: String),
        "slot" => Slot(index: usize),
        "deref" => Deref(local: usize, offset: usize),
        "add" => Add(a: Box<Expr>, b: Box<Expr>),
        "sub" => Sub(a: Box<Expr>, b: Box<Expr>),
        "mul" => Mul(a: Box<Expr>, b: Box<Expr>),
        "eq" => Eq(a: Box<Expr>, b: Box<Expr>),
        "ne" => Ne(a: Box<Expr>, b: Box<Expr>),
        "lt" => Lt(a: Box<Expr>, b: Box<Expr>),
        "le" => Le(a: Box<Expr>, b: Box<Expr>),
        "and" => And(a: Box<Expr>, b: Box<Expr>),
        "or" => Or(a: Box<Expr>, b: Box<Expr>),
        "iff" => Iff(a: Box<Expr>, b: Box<Expr>),
        "not" => Not(term: Box<Expr>),
        "logic" => Logic(item: (Option<String>,String), args: Vec<Expr>),
        "predicate" => Predicate(definitions: Vec<Definition>, args: Vec<Expr>),
    }
}

pub fn number(value: impl std::fmt::Display) -> Expr {
    Expr::Int(value.to_string())
}

pub type Binary = fn(Box<Expr>, Box<Expr>) -> Expr;
pub fn bin(op: Binary, a: Expr, b: Expr) -> Expr {
    op(Box::new(a), Box::new(b))
}

pub fn scalar(values: Vec<Expr>) -> Result<Expr, String> {
    let [v] = <[Expr; 1]>::try_from(values).map_err(|_| "expected one scalar operand")?;
    Ok(v)
}
