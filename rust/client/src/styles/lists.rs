use super::Style::{self, *};
use crate::collections;
use alaya::{
    Expr, ProofResult, Rule, Tactic, Theorem, append, call, cons, constant, eq, lambda, map, nil,
};

const MAP: Rule = Rule::named("List.map_cons");
const REV: Rule = Rule::named("List.reverse_cons");

pub fn composition_tactic(p: &mut Tactic) -> ProofResult<()> {
    p.intro_named("f")?;
    p.intro_named("g")?;
    p.induction(
        |p| p.simp(["List.map_nil"]),
        |p, _, _, ih| p.simp([MAP, ih.into()]),
    )
}

pub(super) fn composition_program(p: &mut Tactic) -> ProofResult<()> {
    p.intro_named("f")?;
    p.intro_named("g")?;
    p.induction(|p| p.auto(), |p, _, _, ih| p.using([MAP, ih.into()]))
}

pub(super) fn composition(style: Style, p: &mut Tactic) -> ProofResult<()> {
    let f = p.intro_named("f")?;
    let g = p.intro_named("g")?;
    p.induction(
        |p| p.simp(["List.map_nil"]),
        |p, x, tail, ih| {
            let composed = lambda(p.type_of(x)?, |y| g.at(f.at(y)));
            let both = |xs: Expr| map(g, map(f, xs));
            let once = |xs: Expr| map(&composed, xs);
            let head = || g.at(f.at(x));
            if style == Calculation {
                p.calc(both(cons(x, tail)), |line| {
                    line.by(cons(head(), both(tail.into())), MAP)?;
                    line.by(cons(head(), once(tail.into())), ih)?;
                    line.by(once(cons(x, tail)), MAP)
                })
            } else {
                let fused = |xs: Expr| eq(both(xs.clone()), once(xs));
                let smaller = p.have("fused_tail", fused(tail.into()), |p| p.exact(ih))?;
                p.show(fused(cons(x, tail)), |p| p.using([MAP, smaller.into()]))
            }
        },
    )
}

fn reverse(xs: impl Into<Expr>) -> Expr {
    call("List.reverse", [xs.into()])
}

pub(super) fn involution(style: Style, p: &mut Tactic, helper: &Theorem) -> ProofResult<()> {
    let distribute = p.lemma(helper, collections::distribute)?;
    p.induction(
        |p| p.simp(["List.reverse_nil"]),
        |p, x, tail, ih| {
            let one = || cons(x, nil());
            let start = || reverse(reverse(cons(x, tail)));
            let twice = || reverse(reverse(tail));
            let single = [
                "List.reverse_cons",
                "List.reverse_nil",
                "List.nil_append",
                "List.cons_append",
            ];
            match style {
                Calculation => p.calc(start(), |line| {
                    line.by(reverse(append(reverse(tail), one())), REV)?;
                    line.by(append(reverse(one()), twice()), distribute)?;
                    line.by(append(reverse(one()), tail), ih)?;
                    line.step(cons(x, tail), |p| p.simp(single))
                }),
                Declarative => {
                    let shorter = p.have("twice_tail", eq(twice(), tail), |p| p.exact(ih))?;
                    let expanded = p.have(
                        "expanded",
                        eq(start(), append(reverse(one()), twice())),
                        |p| p.using([REV, distribute.into()]),
                    )?;
                    p.show(eq(start(), cons(x, tail)), |p| {
                        p.rewrite(expanded)?;
                        p.rewrite(shorter)?;
                        p.simp(single)
                    })
                }
                Program => {
                    let split = p.invoke("split", distribute, [reverse(tail), one()])?;
                    p.rewrite(REV)?;
                    p.rewrite(split)?;
                    p.rewrite(ih)?;
                    p.simp(single)
                }
            }
        },
    )
}

fn length(xs: impl Into<Expr>) -> Expr {
    call("List.length", [xs.into()])
}
fn succ(n: Expr) -> Expr {
    call("Nat.succ", [n])
}
fn le(x: Expr, y: Expr) -> Expr {
    call("Nat.le", [x, y])
}

pub(super) fn filter(style: Style, p: &mut Tactic) -> ProofResult<()> {
    let keep = p.intro_named("keep")?;
    p.induction(
        |p| {
            p.simplify(["List.filter_nil", "List.length_nil"])?;
            p.exact("Nat.le_refl")
        },
        |p, x, tail, ih| {
            p.simplify(["List.filter_cons", "List.length_cons"])?;
            let filtered = || call("List.filter", [keep.into(), tail.into()]);
            let count = || length(filtered());
            let branch = |p: &mut Tactic, kept: bool| {
                let (rule, choice, bound) = if kept {
                    ("Bool.cases_true", "Bool.true", "Nat.succ_le_succ")
                } else {
                    ("Bool.cases_false", "Bool.false", "Nat.le_step")
                };
                let selected = || {
                    call(
                        "Bool.cases",
                        [cons(x, filtered()), filtered(), constant(choice)],
                    )
                };
                let value = || if kept { succ(count()) } else { count() };
                match style {
                    Calculation => {
                        let size = p.have("size", eq(length(selected()), value()), |p| {
                            p.calc(length(selected()), |line| {
                                if kept {
                                    line.by(length(cons(x, filtered())), rule)?;
                                    line.by(value(), "List.length_cons")
                                } else {
                                    line.by(value(), rule)
                                }
                            })
                        })?;
                        p.rewrite(size)?;
                        p.apply(bound)?;
                        p.exact(ih)
                    }
                    Declarative => {
                        let shorter =
                            p.have("filtered_tail", le(count(), length(tail)), |p| p.exact(ih))?;
                        p.simplify([rule, "List.length_cons"])?;
                        p.show(le(value(), succ(length(tail))), |p| {
                            p.using([Rule::named(bound), shorter.into()])
                        })
                    }
                    Program => {
                        let step = p.derive("step", bound, [count(), length(tail)])?;
                        p.simplify([rule, "List.length_cons"])?;
                        p.exact(step)
                    }
                }
            };
            p.cases(keep.at(x), |p| branch(p, true), |p| branch(p, false))
        },
    )
}
