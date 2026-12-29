//! A client can reason about the mathematical value without opening this field.
use alaya::model;
use alaya::spec::{Model, math::Int};

pub struct Counter(i32);

impl Model for Counter {
    type Value = Int;

    #[model]
    fn model(self) -> Self::Value {
        self.0.model()
    }
}

#[alaya::logic]
pub fn advanced(before: Int, after: Int, steps: Int) -> Prop {
    after == before + steps
}

#[alaya::requires(n.model() < i32::MAX.model())]
#[alaya::ensures(advanced(n.model(), result.model(), 1))]
pub fn tick(n: Counter) -> Counter {
    Counter(n.0 + 1)
}

#[alaya::requires(n.model() <= i32::MAX.model() - 2)]
#[alaya::ensures(result.model() == n.model() + 2)]
pub fn twice(n: Counter) -> Counter {
    tick(tick(n))
}

fn main() {
    assert!(twice(Counter(40)).0 == 42);
}
