//! Logical expressions are defined by this example's Lean catalog.
use crate::simplifier::Expr;
use alaya::spec::{Model, Shape, math::Sort, model};

pub enum ExprValue {}

impl Sort for ExprValue {
    fn shape() -> Shape {
        Shape::Named("expr")
    }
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
