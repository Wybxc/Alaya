//! Separate verifier-selected library. These theorems concern a mathematical
//! expression datatype and its interpreter. Neither theorem mentions Rust runs.
use alaya::{
    Catalog, Certificate, Claim, ProofResult, Result, Rule, Tactic, Theorem, prove, theorem,
};

pub fn catalog() -> Catalog {
    Catalog::decode(include_str!("../expressions.json")).expect("invalid expression catalog")
}

#[theorem(catalog = catalog)]
pub fn simplify_sound(e: Expr, env: fn(Nat) -> Int) -> Prop {
    Expr::eval(Expr::simplify(e), env) == Expr::eval(e, env)
}

#[theorem(catalog = catalog)]
pub fn eval_subst(e: Expr, subst: fn(Nat) -> Expr, env: fn(Nat) -> Int) -> Prop {
    Expr::eval(Expr::subst(subst, e), env) == Expr::eval(e, |i: Nat| Expr::eval(subst(i), env))
}

/// A domain-specific proof strategy outside both the checker and the Alaya
/// Rust library. Only binary constructors get recursive hypotheses.
fn by_expression_induction(
    p: &mut Tactic,
    parameters: &[&str],
    equations: &[&[&str]; 4],
) -> ProofResult<()> {
    p.induction_by("Expr.induction", &["Const", "Var", "Add", "Mul"], |i, p| {
        let mut rules: Vec<_> = equations[i].iter().map(|id| Rule::named(id)).collect();
        match i {
            0 => {
                p.intro_named("value")?;
            }
            1 => {
                p.intro_named("index")?;
            }
            _ => {
                p.intro_named("left")?;
                p.intro_named("right")?;
                rules.push(p.assume_named("left_ih")?.into());
                rules.push(p.assume_named("right_ih")?.into());
            }
        }
        for name in parameters {
            p.intro_named(name)?;
        }
        p.simp(rules)
    })
}

fn induct(
    statement: Theorem,
    params: &[&str],
    equations: [&[&str]; 4],
) -> Result<(Claim, Certificate)> {
    let mut allow = vec!["Expr.induction"];
    for id in equations.iter().flat_map(|xs| xs.iter().copied()) {
        if !allow.contains(&id) {
            allow.push(id);
        }
    }
    let goal = Claim::from(statement).using(&allow);
    let cert = prove(&catalog(), &goal, |p| {
        by_expression_induction(p, params, &equations)
    })?;
    Ok((goal, cert))
}

pub fn simplification() -> Result<(Claim, Certificate)> {
    induct(
        simplify_sound()?,
        &["env"],
        [
            &["Expr.simplify_const"],
            &["Expr.simplify_var"],
            &["Expr.simplify_add", "Expr.eval_smartAdd", "Expr.eval_add"],
            &["Expr.simplify_mul", "Expr.eval_mul"],
        ],
    )
}

pub fn substitution() -> Result<(Claim, Certificate)> {
    induct(
        eval_subst()?,
        &["subst", "env"],
        [
            &["Expr.subst_const", "Expr.eval_const"],
            &["Expr.subst_var", "Expr.eval_var"],
            &["Expr.subst_add", "Expr.eval_add"],
            &["Expr.subst_mul", "Expr.eval_mul"],
        ],
    )
}
