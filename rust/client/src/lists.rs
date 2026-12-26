use alaya::{
    Builder, Catalog, Certificate, Claim, Direction, Edge, Inference as I, ROOT, Result, Term, Ty,
    chain,
};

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

pub fn by_library(db: &Catalog, a: Ty) -> Result<(Claim, Certificate)> {
    let goal = Claim::new("append_assoc", statement(&a)).using(&["List.append_assoc"]);
    let mut builder = Builder::default();
    let proof = builder.instantiate(ROOT, db.theorem("List.append_assoc")?, vec![a], vec![])?;
    Ok((goal, builder.finish(proof)))
}

/// Prove associativity for every element type from the two append equations
/// and a general induction theorem. The association lemma is unavailable.
pub fn by_induction(db: &Catalog) -> Result<(Claim, Certificate)> {
    let a = Ty::Param(0);
    let list = Ty::list(a.clone());
    let append = |x, y| Term::append(a.clone(), x, y);
    let cons = |x, xs| Term::cons(a.clone(), x, xs);
    let mut goal = Claim::new("append_assoc_by_induction", statement(&a)).using(&[
        "List.induction",
        "List.nil_append",
        "List.cons_append",
    ]);
    goal.params = 1;
    let mut b = Builder::default();
    let motive = Term::lam(list.clone(), assoc(&a, Term::Var(0)));
    let schema = b.instantiate(
        ROOT,
        db.theorem("List.induction")?,
        vec![a.clone()],
        vec![motive],
    )?;
    let induction = b.step(ROOT, I::Beta(schema, 32));
    let (y, z) = (Term::Var(1), Term::Var(0));
    let yz = append(y.clone(), z.clone());
    let left_path = vec![Edge::Fn, Edge::Arg];

    // Base case. Rewrite both occurrences of nil ++ _.
    let sy = b.variable(ROOT, list.clone());
    let base = b.variable(sy, list.clone());
    let nil_eq = db.theorem("List.nil_append")?;
    let nil_y = b.instantiate(base, nil_eq, vec![a.clone()], vec![y.clone()])?;
    let left = append(append(Term::nil(a.clone()), y.clone()), z.clone());
    let lhs = b.step(
        base,
        I::Rewrite(
            nil_y,
            Direction::Forward,
            left_path.clone(),
            left,
            yz.clone(),
        ),
    );
    let rhs = b.instantiate(base, nil_eq, vec![a.clone()], vec![yz.clone()])?;
    let rev = b.step(base, I::Symm(rhs));
    let base_eq = b.step(base, I::Trans(lhs, rev));
    let for_z = b.step(sy, I::Intro(base_eq));
    let base_proof = b.step(ROOT, I::Intro(for_z));
    let needs_step = b.step(ROOT, I::Apply(induction, base_proof));

    // Step case. The induction hypothesis is local to the third child scope.
    let sx = b.variable(ROOT, a.clone());
    let sxs = b.variable(sx, list.clone());
    let sih = b.assume(sxs, assoc(&a, Term::Var(0)));
    let sy = b.variable(sih, list.clone());
    let step = b.variable(sy, list);
    let (x, xs) = (Term::Var(3), Term::Var(2));
    let cons_eq = db.theorem("List.cons_append")?;
    let xy = append(xs.clone(), y.clone());
    let lhs = append(append(cons(x.clone(), xs.clone()), y.clone()), z.clone());
    let mid = append(cons(x.clone(), xy.clone()), z.clone());
    let inner = b.instantiate(
        step,
        cons_eq,
        vec![a.clone()],
        vec![x.clone(), xs.clone(), y.clone()],
    )?;
    let first = b.step(
        step,
        I::Rewrite(inner, Direction::Forward, left_path, lhs, mid),
    );
    let second = b.instantiate(
        step,
        cons_eq,
        vec![a.clone()],
        vec![x.clone(), xy, z.clone()],
    )?;
    let ih = b.step(step, I::Hyp(0));
    let instantiated = b.step(step, I::Specialize(ih, vec![y, z]));
    let prepend = Term::poly("List.cons", [a.clone()]).app(x.clone());
    let fixed = b.step(step, I::Refl(prepend));
    let third = b.step(step, I::Congr(fixed, instantiated));
    let rhs = b.instantiate(step, cons_eq, vec![a], vec![x, xs, yz])?;
    let fourth = b.step(step, I::Symm(rhs));
    let mut step_proof = chain(&mut b, step, first, [second, third, fourth]);
    for parent in [sy, sih, sxs, sx, ROOT] {
        step_proof = b.step(parent, I::Intro(step_proof));
    }
    let done = b.step(ROOT, I::Apply(needs_step, step_proof));
    Ok((goal, b.finish(done)))
}
