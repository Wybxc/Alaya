//! Compare proof styles for both expression transformations. Each of them
//! commutes with evaluation, with a different environment on the right.
use super::Style::{self, *};
use crate::expressions::{SIMPLIFY, SUBSTITUTE};
use alaya::{Expr, Local, ProofResult, Rule, Tactic, Ty, call, eq, lambda};

pub(super) fn simplify(style: Style, p: &mut Tactic) -> ProofResult<()> {
    induction(style, p, false)
}

pub(super) fn substitute(style: Style, p: &mut Tactic) -> ProofResult<()> {
    induction(style, p, true)
}

fn eval(e: impl Into<Expr>, env: impl Into<Expr>) -> Expr {
    call("Expr.eval", [e.into(), env.into()])
}

fn induction(style: Style, p: &mut Tactic, substitution: bool) -> ProofResult<()> {
    let laws = if substitution { SUBSTITUTE } else { SIMPLIFY };
    p.induction_by("Expr.induction", &["Const", "Var", "Add", "Mul"], |i, p| {
        let equations = laws[i].iter().copied();
        if i < 2 {
            p.intro_named(if i == 0 { "value" } else { "index" })?;
            if substitution {
                p.intro_named("subst")?;
            }
            p.intro_named("env")?;
            return p.simp(equations);
        }
        let x = p.intro_named("x")?;
        let y = p.intro_named("y")?;
        let hx = p.assume_named("ih_x")?;
        let hy = p.assume_named("ih_y")?;
        let subst = substitution.then(|| p.intro_named("subst")).transpose()?;
        let env = p.intro_named("env")?;
        let (ctor, op) = if i == 2 {
            ("Expr.add", "Int.add")
        } else {
            ("Expr.mul", "Int.mul")
        };
        let combine = |a, b| call(op, [a, b]);
        let original = || call(ctor, [x.into(), y.into()]);
        let lhs = |e: Expr| match subst {
            Some(s) => eval(call("Expr.subst", [s.into(), e]), env),
            None => eval(call("Expr.simplify", [e]), env),
        };
        let rhs = |e: Expr| match subst {
            Some(s) => eval(e, lambda(Ty::nat(), |j| eval(s.at(j), env))),
            None => eval(e, env),
        };
        match style {
            Calculation => p.calc(lhs(original()), |line| {
                line.step(combine(lhs(x.into()), lhs(y.into())), |p| p.simp(equations))?;
                line.by(combine(rhs(x.into()), lhs(y.into())), hx)?;
                line.by(combine(rhs(x.into()), rhs(y.into())), hy)?;
                line.by(
                    rhs(original()),
                    if i == 2 {
                        "Expr.eval_add"
                    } else {
                        "Expr.eval_mul"
                    },
                )
            }),
            Declarative => {
                let commutes = |e: Local| eq(lhs(e.into()), rhs(e.into()));
                let a = p.have("left", commutes(x), |p| p.exact(hx))?;
                let b = p.have("right", commutes(y), |p| p.exact(hy))?;
                p.show(eq(lhs(original()), rhs(original())), |p| {
                    p.using(equations.map(Rule::named).chain([a.into(), b.into()]))
                })
            }
            Program => {
                let args = || subst.into_iter().chain([env]);
                let a = p.invoke("left", hx, args())?;
                let b = p.invoke("right", hy, args())?;
                p.simp(equations.map(Rule::named).chain([a.into(), b.into()]))
            }
        }
    })
}
