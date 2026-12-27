//! Projections used by contracts and separate resource predicates.
use super::{Model, Ownable, math, model, predicate};

impl Model for i32 {
    type Value = math::Int;

    #[model]
    fn model(self) -> Self::Value {
        int(self)
    }
}

impl Model for i64 {
    type Value = math::Int;

    #[model]
    fn model(self) -> Self::Value {
        int(self)
    }
}

impl Model for usize {
    type Value = math::Nat;

    #[model]
    fn model(self) -> Self::Value {
        nat(self)
    }
}

impl<A: Model, B: Model> Model for (A, B) {
    type Value = (A::Value, B::Value);

    #[model]
    fn model(self) -> Self::Value {
        (self.0.model(), self.1.model())
    }
}

impl<T: Model> Model for Box<T> {
    type Value = T::Value;

    #[model]
    fn model(self) -> Self::Value {
        (*self).model()
    }
}

impl<T: Model> Ownable for Box<T> {
    #[predicate]
    fn own(self, value: Self::Value) {
        (*self).own(value)
    }
}

impl<T: Model> Model for &mut T {
    type Value = math::Loan<T::Value>;

    #[model]
    fn model(self) -> Self::Value {
        loan(self)
    }
}

impl<T: Model> Ownable for &mut T {
    #[predicate]
    fn own(self, value: Self::Value) {
        exclusive(self, value.entry, value.on_release)
    }
}
