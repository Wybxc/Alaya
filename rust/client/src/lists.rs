//! Four proof programs, one statement, one restricted set of dependencies.
pub use crate::handwritten::statement;
use alaya::{
    Catalog, Certificate, Claim, Local, ProofResult, Rule, Tactic, Ty, append, cons, eq, nil,
    prove, rev,
};

const NIL: Rule = Rule::named("List.nil_append");
const CONS: Rule = Rule::named("List.cons_append");

pub fn by_library(db: &Catalog, a: Ty) -> ProofResult<(Claim, Certificate)> {
    let goal = Claim::new("append_assoc", statement(&a)).using(&["List.append_assoc"]);
    let proof = prove(db, &goal, |p| p.exact("List.append_assoc"))?;
    Ok((goal, proof))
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

fn lists(p: &mut Tactic) -> ProofResult<(Local, Local)> {
    Ok((p.intro_named("ys")?, p.intro_named("zs")?))
}

pub fn tactic(p: &mut Tactic) -> ProofResult<()> {
    p.induction(
        |p| {
            lists(p)?;
            p.simp([NIL])
        },
        |p, _, _, ih| {
            lists(p)?;
            p.simp([CONS, ih.into()])
        },
    )
}

pub fn calculation(p: &mut Tactic) -> ProofResult<()> {
    p.induction(
        |p| {
            let (ys, zs) = lists(p)?;
            p.calc(append(append(nil(), ys), zs), |line| {
                line.by(append(ys, zs), NIL)?;
                line.by(append(nil(), append(ys, zs)), rev(NIL))
            })
        },
        |p, x, tail, ih| {
            let (ys, zs) = lists(p)?;
            p.calc(append(append(cons(x, tail), ys), zs), |line| {
                line.by(append(cons(x, append(tail, ys)), zs), CONS)?;
                line.by(cons(x, append(append(tail, ys), zs)), CONS)?;
                line.by(cons(x, append(tail, append(ys, zs))), ih)?;
                line.by(append(cons(x, tail), append(ys, zs)), rev(CONS))
            })
        },
    )
}

pub fn declarative(p: &mut Tactic) -> ProofResult<()> {
    p.induction(
        |p| {
            lists(p)?;
            p.using([NIL])
        },
        |p, x, tail, ih| {
            let (ys, zs) = lists(p)?;
            let assoc = |xs| eq(append(append(&xs, ys), zs), append(xs, append(ys, zs)));
            let smaller = p.have("smaller", assoc(tail.into()), |p| p.exact(ih))?;
            p.show(assoc(cons(x, tail)), |p| p.using([CONS, smaller.into()]))
        },
    )
}

pub fn program(p: &mut Tactic) -> ProofResult<()> {
    p.induction(
        |p| {
            lists(p)?;
            p.auto()
        },
        |p, _, _, recurse| {
            let (ys, zs) = lists(p)?;
            let smaller = p.invoke("smaller", recurse, [ys, zs])?;
            p.using([CONS, smaller.into()])
        },
    )
}

pub fn by_induction(db: &Catalog) -> ProofResult<(Claim, Certificate)> {
    let goal = induction_claim();
    let proof = prove(db, &goal, calculation)?;
    Ok((goal, proof))
}
