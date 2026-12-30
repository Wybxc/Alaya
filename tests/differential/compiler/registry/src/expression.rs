//! Recursive type used to compare selected and serialized model declarations.
use alaya::spec::{Model, Shape, math::Sort, model};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Const(i64),
    Var(usize),
    Add(Box<Expr>, Box<Expr>),
    Mul(Box<Expr>, Box<Expr>),
}

pub enum ExprValue {}

impl Sort for ExprValue {
    const SHAPE: Shape = Shape::Named("expr");
}

impl Model for Expr {
    type Value = ExprValue;

    #[model]
    fn model(self) -> Self::Value {
        match self {
            Self::Const(n) => Self::Value::Const(n.model()),
            Self::Var(i) => Self::Value::Var(i.model()),
            Self::Add(x, y) => Self::Value::Add(x.model(), y.model()),
            Self::Mul(x, y) => Self::Value::Mul(x.model(), y.model()),
        }
    }
}
