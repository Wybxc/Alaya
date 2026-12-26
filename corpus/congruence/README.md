# Keeping the changed arguments visible

Where does each local equality enter the larger argument? Compare the
same proof with two spellings of one row. Both show the two induction
hypotheses, in the order of the operands. Both replay without search.

```rust
_ == eval(x, mapped) * eval(y, mapped)
    => Eq::congr(Eq::congr(Eq::refl(Int::mul), left), right);
```

```rust
_ == eval(x, mapped) * eval(y, mapped) => Eq::lift(left, right);
```

I prefer the second spelling when the calculation already displays the
whole context. The multiplication sign shows what stays fixed. The two
names tell us what changes. In isolation, without a visible equality,
the longer constructor gives more information.

## Reversing append and reversing twice

In the final Cons branch, look for the use of `reverse_append`. On the
next line `single` and `ih` now stand together as its two consequences.
The helper and the singleton calculation are complete. Compare
[the same three proofs using the primitive constructors](../../crates/examples/src/structural.rs)
and [the shorter proofs with holes](../reverse_reverse/README.md).

<!-- sample structural closed -->
[structural.rs](structural.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod structural {
    #[decreases(xs)]
    pub fn append_assoc<A>(
        xs: List<A>,
        ys: List<A>,
        zs: List<A>,
    ) -> proof!(append(append(xs, ys), zs) == append(xs, append(ys, zs))) {
        match xs {
            Nil => calc! {
                append(append(xs, ys), zs) == append(ys, zs) => Eq::lift(List::nil_append(ys));
                _ == append(xs, append(ys, zs)) => Eq::symm(List::nil_append(append(ys, zs)));
            },
            Cons(x, tail) => {
                let ih = append_assoc(tail, ys, zs);
                calc! {
                    append(append(xs, ys), zs) == append(cons(x, append(tail, ys)), zs)
                        => Eq::lift(List::cons_append(x, tail, ys));
                    _ == cons(x, append(append(tail, ys), zs))
                        => List::cons_append(x, append(tail, ys), zs);
                    _ == cons(x, append(tail, append(ys, zs))) => Eq::lift(ih);
                    _ == append(xs, append(ys, zs))
                        => Eq::symm(List::cons_append(x, tail, append(ys, zs)));
                }
            }
        }
    }

    #[decreases(xs)]
    fn reverse_append<A>(
        xs: List<A>,
        ys: List<A>,
    ) -> proof!(reverse(append(xs, ys)) == append(reverse(ys), reverse(xs))) {
        match xs {
            Nil => calc! {
                reverse(append(xs, ys)) == reverse(ys) => Eq::lift(List::nil_append(ys));
                _ == append(reverse(ys), nil()) => Eq::symm(List::append_nil(reverse(ys)));
                _ == append(reverse(ys), reverse(xs))
                    => Eq::lift(Eq::symm(List::reverse_nil::<A>()));
            },
            Cons(x, tail) => {
                let one = cons(x, nil());
                let ih = reverse_append(tail, ys);
                calc! {
                    reverse(append(xs, ys)) == reverse(cons(x, append(tail, ys)))
                        => Eq::lift(List::cons_append(x, tail, ys));
                    _ == append(reverse(append(tail, ys)), one)
                        => List::reverse_cons(x, append(tail, ys));
                    _ == append(append(reverse(ys), reverse(tail)), one) => Eq::lift(ih);
                    _ == append(reverse(ys), append(reverse(tail), one))
                        => append_assoc(reverse(ys), reverse(tail), one);
                    _ == append(reverse(ys), reverse(xs))
                        => Eq::lift(Eq::symm(List::reverse_cons(x, tail)));
                }
            }
        }
    }

    #[decreases(xs)]
    pub fn reverse_reverse<A>(xs: List<A>) -> proof!(reverse(reverse(xs)) == xs) {
        match xs {
            Nil => Eq::trans(Eq::lift(List::reverse_nil::<A>()), List::reverse_nil::<A>()),
            Cons(x, tail) => {
                let one = cons(x, nil());
                let ih = reverse_reverse(tail);
                let single = calc! {
                    reverse(one) == append(reverse(nil()), one) => List::reverse_cons(x, nil());
                    _ == append(nil(), one) => Eq::lift(List::reverse_nil::<A>());
                    _ == one => List::nil_append(one);
                };
                calc! {
                    reverse(reverse(xs)) == reverse(append(reverse(tail), one))
                        => Eq::lift(List::reverse_cons(x, tail));
                    _ == append(reverse(one), reverse(reverse(tail)))
                        => reverse_append(reverse(tail), one);
                    _ == append(one, tail) => Eq::lift(single, ih);
                    _ == cons(x, append(nil(), tail)) => List::cons_append(x, nil(), tail);
                    _ == xs => Eq::lift(List::nil_append(tail));
                }
            }
        }
    }
}
```
<!-- /sample -->

## Case equations and two induction hypotheses

The filter proof names which Boolean value a branch gives us. Lifting
that equality changes precisely the selector, leaving the two candidate
lists in place. In substitution the operator stays fixed while the two
values change. Compare [the primitive version](../../crates/examples/src/induction.rs).

<!-- sample induction closed -->
[induction.rs](induction.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod induction {
    #[decreases(xs)]
    pub fn filter_length_le<A>(
        keep: fn(A) -> Bool,
        xs: List<A>,
    ) -> proof!(length(filter(keep, xs)) <= length(xs)) {
        match xs {
            Nil => transport(Eq::lift(List::filter_nil(keep)), Nat::le_refl(length(xs))),
            Cons(x, tail) => {
                let ih = filter_length_le(keep, tail);
                let rest = filter(keep, tail);
                let yes = cons(x, rest);
                let split = List::filter_cons(keep, x, tail);
                let total = List::length_cons(x, tail);

                match keep(x) {
                    #[given(included)]
                    true => {
                        let size = calc! {
                            length(filter(keep, xs)) == length(Bool::cases(yes, rest, keep(x)))
                                => Eq::lift(split);
                            _ == length(Bool::cases(yes, rest, true)) => Eq::lift(included);
                            _ == length(yes) => Eq::lift(Bool::cases_true(yes, rest));
                            _ == succ(length(rest)) => List::length_cons(x, rest);
                        };
                        transport(Eq::lift(size, total), Nat::succ_le_succ(ih))
                    }
                    #[given(excluded)]
                    false => {
                        let size = calc! {
                            length(filter(keep, xs)) == length(Bool::cases(yes, rest, keep(x)))
                                => Eq::lift(split);
                            _ == length(Bool::cases(yes, rest, false)) => Eq::lift(excluded);
                            _ == length(rest) => Eq::lift(Bool::cases_false(yes, rest));
                        };
                        transport(Eq::lift(size, total), Nat::le_step(ih))
                    }
                }
            }
        }
    }

    #[decreases(e)]
    pub fn eval_subst(
        e: Expr,
        s: fn(Nat) -> Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(subst(s, e), env) == eval(e, |i| eval(s(i), env))) {
        match e {
            Const(n) => {
                let mapped = |i: Nat| eval(s(i), env);
                calc! {
                    eval(subst(s, e), env) == eval(e, env) => Eq::lift(Expr::subst_const(s, n));
                    _ == n => Expr::eval_const(n, env);
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_const(n, mapped));
                }
            }
            Var(i) => {
                let mapped = |j: Nat| eval(s(j), env);
                calc! {
                    eval(subst(s, e), env) == eval(s(i), env) => Eq::lift(Expr::subst_var(s, i));
                    _ == eval(e, mapped) => Eq::symm(normalize(Expr::eval_var(i, mapped), 128));
                }
            }
            Add(x, y) => {
                let mapped = |i: Nat| eval(s(i), env);
                let left = eval_subst(x, s, env);
                let right = eval_subst(y, s, env);
                calc! {
                    eval(subst(s, e), env) == eval(Expr::add(subst(s, x), subst(s, y)), env)
                        => Eq::lift(Expr::subst_add(s, x, y));
                    _ == eval(subst(s, x), env) + eval(subst(s, y), env)
                        => Expr::eval_add(subst(s, x), subst(s, y), env);
                    _ == eval(x, mapped) + eval(y, mapped) => Eq::lift(left, right);
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_add(x, y, mapped));
                }
            }
            Mul(x, y) => {
                let mapped = |i: Nat| eval(s(i), env);
                let left = eval_subst(x, s, env);
                let right = eval_subst(y, s, env);
                calc! {
                    eval(subst(s, e), env) == eval(Expr::mul(subst(s, x), subst(s, y)), env)
                        => Eq::lift(Expr::subst_mul(s, x, y));
                    _ == eval(subst(s, x), env) * eval(subst(s, y), env)
                        => Expr::eval_mul(subst(s, x), subst(s, y), env);
                    _ == eval(x, mapped) * eval(y, mapped) => Eq::lift(left, right);
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_mul(x, y, mapped));
                }
            }
        }
    }
}
```
<!-- /sample -->
