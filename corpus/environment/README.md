# Why the environment changes in `eval_subst`

[Back to the corpus](../README.md) · [Earlier comparison](../eval_subst/README.md)

For any expression `e`, substitution `s` and environment `env`, evaluate
`subst(s, e)` at `env`. The same value is obtained by evaluating `e`
at an environment mapping each variable `i` to the value of `s(i)` at
`env`. The variable case explains this choice. The two children of a
binary operation must both use that **same** environment.

I would introduce `mapped` once and give the change of notation its own
line. In the variable case, each reason sits below the endpoint it establishes.

| From the definition of substitution | Change of notation | Read a variable |
| --- | --- | --- |
| `eval(s(i), env)` | `mapped(i)` | `eval(e, mapped)` |
| `Eq::lift(Expr::subst_var(s, i))` | `Eq::beta()` | `Eq::symm(Expr::eval_var(i, mapped))` |

The two variables named `i` have different scopes. One is a parameter of a
mathematical function. The other comes from the constructor pattern.

## Give the change of environment a line

This is the version I would use to teach the argument without relying on a
solver. `Eq::beta()` checks a computation at the displayed equality. The
last line now applies the variable law without also asking it to explain
the definition of `mapped`. Each operator has a visible line where both
induction hypotheses are used.

<!-- sample beta closed -->
[beta.rs](beta.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod induction {
    #[decreases(e)]
    pub fn eval_subst(
        e: Expr,
        s: fn(Nat) -> Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(subst(s, e), env) == eval(e, |i| eval(s(i), env))) {
        let mapped = |i: Nat| eval(s(i), env);
        match e {
            Const(n) => {
                calc! {
                    eval(subst(s, e), env) == eval(e, env) => Eq::lift(Expr::subst_const(s, n));
                    _ == n => Expr::eval_const(n, env);
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_const(n, mapped));
                }
            }
            Var(i) => {
                calc! {
                    eval(subst(s, e), env) == eval(s(i), env) => Eq::lift(Expr::subst_var(s, i));
                    _ == mapped(i) => Eq::beta();
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_var(i, mapped));
                }
            }
            Add(x, y) => {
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

## Keep the mathematical steps and automate the calculations

Here I prefer the shorter operator cases for a reader who already knows
the evaluator. Keep the two recursive calls and the whole variable case.
An `auto()` on the middle line would obscure which pair of expressions
is related by induction. This version requests five proofs. With search
disabled, it fails until those holes are filled.

<!-- sample focus search -->
[focus.rs](focus.rs) · **Replayed with explicit holes**

```rust
#[svr_proof::module]
pub mod induction {
    #[decreases(e)]
    pub fn eval_subst(
        e: Expr,
        s: fn(Nat) -> Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(subst(s, e), env) == eval(e, |i| eval(s(i), env))) {
        let mapped = |i: Nat| eval(s(i), env);
        match e {
            Const(_) => auto(),
            Var(i) => {
                calc! {
                    eval(subst(s, e), env) == eval(s(i), env) => Eq::lift(Expr::subst_var(s, i));
                    _ == mapped(i) => Eq::beta();
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_var(i, mapped));
                }
            }
            Add(x, y) => {
                let left = eval_subst(x, s, env);
                let right = eval_subst(y, s, env);
                calc! {
                    eval(subst(s, e), env) == eval(subst(s, x), env) + eval(subst(s, y), env)
                        => auto();
                    _ == eval(x, mapped) + eval(y, mapped) => Eq::lift(left, right);
                    _ == eval(e, mapped) => auto();
                }
            }
            Mul(x, y) => {
                let left = eval_subst(x, s, env);
                let right = eval_subst(y, s, env);
                calc! {
                    eval(subst(s, e), env) == eval(subst(s, x), env) * eval(subst(s, y), env)
                        => auto();
                    _ == eval(x, mapped) * eval(y, mapped) => Eq::lift(left, right);
                    _ == eval(e, mapped) => auto();
                }
            }
        }
    }
}
```
<!-- /sample -->

## Compress the change into the variable law

This is just as explicit about evidence as the first version. It uses
`normalize` on the supplied proof. A reader has to expand the conclusion
of `eval_var`, identify the redex and then reverse the equation. Saving
one row seems a poor exchange at the point that motivates the theorem.

<!-- sample once closed -->
[once.rs](once.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod induction {
    #[decreases(e)]
    pub fn eval_subst(
        e: Expr,
        s: fn(Nat) -> Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(subst(s, e), env) == eval(e, |i| eval(s(i), env))) {
        let mapped = |i: Nat| eval(s(i), env);
        match e {
            Const(n) => {
                calc! {
                    eval(subst(s, e), env) == eval(e, env) => Eq::lift(Expr::subst_const(s, n));
                    _ == n => Expr::eval_const(n, env);
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_const(n, mapped));
                }
            }
            Var(i) => {
                calc! {
                    eval(subst(s, e), env) == eval(s(i), env) => Eq::lift(Expr::subst_var(s, i));
                    _ == eval(e, mapped) => Eq::symm(normalize(Expr::eval_var(i, mapped), 128));
                }
            }
            Add(x, y) => {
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

## Reintroduce the abbreviation in every branch

Each branch stands alone. This helps if taken out of context, but checking
that all four definitions agree interrupts the argument. The binder
even changes spelling in the variable case to avoid the pattern name.

<!-- sample repeat closed -->
[repeat.rs](repeat.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod induction {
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

## What the comparison holds fixed

The [test](../../scripts/styles.py) compares the public law against
the original induction book, checks the catalog and the actual
dependencies, and runs the independent checker. `repeat` and `once`
give the same 17 obligations, permissions, assigned proofs and assembly
after accounting for source locations and renaming generated names.
`beta` adds a real eighteenth obligation. Its expression elaborates to
reflexivity followed by conversion. `focus` has 13 obligations, including
five holes. The versions use the same induction principle and equations.
[FocusedBook](../../FocusedBook.lean) compares the two variable rows
in Lean. The branch moves earlier because the calculation on constants
is folded into one request. The variable equation, context, allowed
rules and written justification stay the same. Even adding a redundant
reflexivity to the fixed answer is rejected. Adding an unused rule
outside the palette to the proof of the constant case also fails.
The reading preferences above are design judgments.

Run `lake env python3 scripts/styles.py environment` after the
[corpus prerequisites](../README.md).
