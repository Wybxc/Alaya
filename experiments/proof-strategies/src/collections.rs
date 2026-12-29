//! Proofs that require a local lemma or explicit case analysis.
use alaya::{
    Catalog, Certificate, Claim, ProofResult, Result, Rule, Tactic, Term, Ty, goal, prove,
};

#[goal]
pub(crate) fn reverse_append<A>(xs: List<A>, ys: List<A>) -> Prop {
    reverse(append(xs, ys)) == append(reverse(ys), reverse(xs))
}

#[goal]
fn reverse_reverse<A>(xs: List<A>) -> Prop {
    reverse(reverse(xs)) == xs
}

pub(crate) fn distribute(p: &mut Tactic) -> ProofResult<()> {
    p.induction(
        |p| {
            p.intro_named("ys")?;
            p.simp(["List.nil_append", "List.reverse_nil", "List.append_nil"])
        },
        |p, _, _, ih| {
            p.intro_named("ys")?;
            p.simp([
                Rule::named("List.cons_append"),
                Rule::named("List.reverse_cons"),
                ih.into(),
                Rule::named("List.append_assoc"),
            ])
        },
    )
}

pub fn involution(db: &Catalog) -> Result<(Claim, Certificate)> {
    let claim = Claim::from(reverse_reverse()?).using(&[
        "List.induction",
        "List.reverse_nil",
        "List.reverse_cons",
        "List.nil_append",
        "List.cons_append",
        "List.append_nil",
        "List.append_assoc",
    ]);
    let helper = reverse_append()?;
    let cert = prove(db, &claim, |p| {
        let distribute = p.lemma(&helper, distribute)?;
        p.induction(
            |p| p.simp(["List.reverse_nil"]),
            |p, _, _, ih| {
                p.simp([
                    distribute.into(),
                    ih.into(),
                    Rule::named("List.reverse_cons"),
                    Rule::named("List.reverse_nil"),
                    Rule::named("List.cons_append"),
                    Rule::named("List.nil_append"),
                ])
            },
        )
    })?;
    Ok((claim, cert))
}

#[goal]
fn filter_length_le<A>(predicate: fn(A) -> Bool, xs: List<A>) -> Prop {
    length(filter(predicate, xs)) <= length(xs)
}

pub fn filter_bound(db: &Catalog) -> Result<(Claim, Certificate)> {
    let claim = Claim::from(filter_length_le()?).using(&[
        "List.induction",
        "List.filter_nil",
        "List.filter_cons",
        "List.length_nil",
        "List.length_cons",
        "Bool.induction",
        "Bool.cases_true",
        "Bool.cases_false",
        "Nat.le_refl",
        "Nat.succ_le_succ",
        "Nat.le_step",
    ]);
    let cert = prove(db, &claim, |p| {
        let keep = p.intro_named("keep")?;
        p.induction(
            |p| {
                p.simplify(["List.filter_nil", "List.length_nil"])?;
                p.exact("Nat.le_refl")
            },
            |p, x, _, ih| {
                p.simplify(["List.filter_cons", "List.length_cons"])?;
                p.cases(
                    keep.at(x),
                    |p| {
                        p.simplify(["Bool.cases_true", "List.length_cons"])?;
                        p.apply("Nat.succ_le_succ")?;
                        p.exact(ih)
                    },
                    |p| {
                        p.simplify(["Bool.cases_false"])?;
                        p.apply("Nat.le_step")?;
                        p.exact(ih)
                    },
                )
            },
        )
    })?;
    Ok((claim, cert))
}

pub fn under_lambda(db: &Catalog) -> Result<(Claim, Certificate)> {
    let n = Ty::nat();
    let f = Term::lam(
        n.clone(),
        Term::binary("Nat.add", Term::Var(0), Term::nat(0)),
    );
    let g = Term::lam(n.clone(), Term::Var(0));
    let list = Ty::list(n.clone());
    let map = |fn_| {
        Term::poly("List.map", [n.clone(), n.clone()])
            .app(fn_)
            .app(Term::Var(0))
    };
    let claim = Claim::new(
        "map_identity",
        Term::all(list.clone(), Term::eq(list, map(f), map(g))),
    )
    .using(&["Nat.add_zero"]);
    let proof = prove(db, &claim, |ctx| {
        ctx.intro_named("xs")?;
        ctx.simp(["Nat.add_zero"])
    })?;
    Ok((claim, proof))
}
