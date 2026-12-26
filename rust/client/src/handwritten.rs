//! Handwritten Logic IR for cross-checking the surface language.
use alaya::{Claim, Term, Ty};

pub fn assoc(a: &Ty, xs: Term) -> Term {
    let list = Ty::list(a.clone());
    let app = |x, y| Term::append(a.clone(), x, y);
    let x = xs.shift(2).expect("the example uses small indices");
    let y = Term::Var(1);
    let z = Term::Var(0);
    Term::all(
        list.clone(),
        Term::all(
            list.clone(),
            Term::eq(
                list,
                app(app(x.clone(), y.clone()), z.clone()),
                app(x, app(y, z)),
            ),
        ),
    )
}

pub fn statement(a: &Ty) -> Term {
    Term::all(Ty::list(a.clone()), assoc(a, Term::Var(0)))
}

pub fn induction_claim() -> Claim {
    let mut goal = Claim::new("append_assoc_by_induction", statement(&Ty::Param(0))).using(&[
        "List.induction",
        "List.nil_append",
        "List.cons_append",
    ]);
    goal.params = 1;
    goal
}
