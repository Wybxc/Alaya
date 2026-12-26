use alaya::{Certificate, Claim, Definition, Result, Tactic, Term, Ty};

pub fn even(ty: Ty) -> Definition {
    let (mul, two) = if ty == Ty::int() {
        ("Int.mul", Term::int(2))
    } else {
        ("Nat.mul", Term::nat(2))
    };
    Definition::new(
        "even",
        0,
        vec![ty.clone()],
        Ty::Prop,
        Term::exists(
            ty.clone(),
            Term::eq(ty, Term::Var(1), Term::binary(mul, two, Term::Var(0))),
        ),
    )
}

pub fn double_even(ty: Ty) -> Claim {
    let f = even(ty.clone());
    let (mul, two) = if ty == Ty::int() {
        ("Int.mul", Term::int(2))
    } else {
        ("Nat.mul", Term::nat(2))
    };
    let x = Term::binary(mul, two, Term::Var(0));
    Claim::new("double_is_even", Term::all(ty, f.call([], [x]))).with(f)
}

pub fn prove_even(claim: &Claim) -> Result<Certificate> {
    let mut ctx = Tactic::new(claim)?;
    let n = ctx.intro_named("n")?;
    ctx.unfold("even")?;
    ctx.exists(n)?;
    ctx.refl()?;
    Ok(ctx.finish()?)
}
