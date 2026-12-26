# Evaluation after substitution

Evaluate the original syntax in an environment that evaluates the
replacement for each variable. The recursion follows the expression,
including both children of a binary constructor. The substitution and
environment are mathematical functions.

## Show the two recursive calls

<!-- sample calls search -->
[calls.rs](calls.rs) · **Replayed with explicit holes**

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
            Const(_) | Var(_) => auto(),
            Add(x, y) | Mul(x, y) => {
                let left = eval_subst(x, s, env);
                let right = eval_subst(y, s, env);
                auto()
            }
        }
    }
}
```
<!-- /sample -->

The grouped patterns show that the same argument works for addition and
multiplication. The variable case disappears into automation, even
though this is where the new environment matters.

## Suppress the repeated parameters

<!-- sample forward search -->
[forward.rs](forward.rs) · **Replayed with explicit holes**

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
            Const(_) | Var(_) => auto(),
            Add(x, y) | Mul(x, y) => {
                let left = eval_subst(x, ..);
                let right = eval_subst(y, ..);
                auto()
            }
        }
    }
}
```
<!-- /sample -->

In this experiment a single `..` forwards unchanged mathematical
parameters at their declared positions in a recursive let binding.
The complete program and jobs must match the preceding version byte
for byte. Forwarding neither chooses a proof nor supplies the smaller
argument. Here I prefer the explicit calls. Two short names tell us that
both subtrees see exactly the same substitution and environment.
The shorthand would be more useful with a longer invariant telescope.

## State the common change of environment

<!-- sample rows search -->
[rows.rs](rows.rs) · **Replayed with explicit holes**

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
            Const(_) | Var(_) => auto(),
            Add(x, y) => {
                let left = eval_subst(x, s, env);
                let right = eval_subst(y, s, env);
                let mapped = |i: Nat| eval(s(i), env);
                calc! {
                    eval(subst(s, e), env) == eval(subst(s, x), env) + eval(subst(s, y), env) => auto();
                    _ == eval(x, mapped) + eval(y, mapped)
                        => Eq::congr(Eq::congr(Eq::refl(Int::add), left), right);
                    _ == eval(e, mapped) => auto();
                }
            }
            Mul(x, y) => {
                let left = eval_subst(x, s, env);
                let right = eval_subst(y, s, env);
                let mapped = |i: Nat| eval(s(i), env);
                calc! {
                    eval(subst(s, e), env) == eval(subst(s, x), env) * eval(subst(s, y), env) => auto();
                    _ == eval(x, mapped) * eval(y, mapped)
                        => Eq::congr(Eq::congr(Eq::refl(Int::mul), left), right);
                    _ == eval(e, mapped) => auto();
                }
            }
        }
    }
}
```
<!-- /sample -->

These calculations earn the extra space when the reader needs to see
the two induction hypotheses used together. Giving `mapped` a name
helps distinguish evaluating a substituted tree from changing the
environment. The two operator cases now repeat almost all the text.

## Show why this environment works

<!-- sample variable search -->
[variable.rs](variable.rs) · **Replayed with explicit holes**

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
            Const(_) => auto(),
            Var(i) => {
                let mapped = |j: Nat| eval(s(j), env);
                calc! {
                    eval(subst(s, e), env) == eval(s(i), env)
                        => Eq::congr(Eq::congr(Eq::refl(Expr::eval), Expr::subst_var(s, i)), Eq::refl(env));
                    _ == eval(e, mapped) => Eq::symm(normalize(Expr::eval_var(i, mapped), 128));
                }
            }
            Add(x, y) | Mul(x, y) => {
                let left = eval_subst(x, s, env);
                let right = eval_subst(y, s, env);
                auto()
            }
        }
    }
}
```
<!-- /sample -->

This is my choice for the main theorem. It keeps the two calls
together and singles out the variable equation. Substituting a
variable first and looking it up in the new environment must give
the same value. The final hole still asks for the computational work in both
binary branches.

## Expose every reduction

<!-- sample complete closed -->
[complete.rs](complete.rs) · **Replayed without search**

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
                    eval(subst(s, e), env) == eval(e, env)
                        => Eq::congr(Eq::congr(Eq::refl(Expr::eval), Expr::subst_const(s, n)), Eq::refl(env));
                    _ == n => Expr::eval_const(n, env);
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_const(n, mapped));
                }
            }
            Var(i) => {
                let mapped = |j: Nat| eval(s(j), env);
                calc! {
                    eval(subst(s, e), env) == eval(s(i), env)
                        => Eq::congr(Eq::congr(Eq::refl(Expr::eval), Expr::subst_var(s, i)), Eq::refl(env));
                    _ == eval(e, mapped) => Eq::symm(normalize(Expr::eval_var(i, mapped), 128));
                }
            }
            Add(x, y) => {
                let mapped = |i: Nat| eval(s(i), env);
                let left = eval_subst(x, s, env);
                let right = eval_subst(y, s, env);
                calc! {
                    eval(subst(s, e), env) == eval(Expr::add(subst(s, x), subst(s, y)), env)
                        => Eq::congr(Eq::congr(Eq::refl(Expr::eval), Expr::subst_add(s, x, y)), Eq::refl(env));
                    _ == eval(subst(s, x), env) + eval(subst(s, y), env)
                        => Expr::eval_add(subst(s, x), subst(s, y), env);
                    _ == eval(x, mapped) + eval(y, mapped)
                        => Eq::congr(Eq::congr(Eq::refl(Int::add), left), right);
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_add(x, y, mapped));
                }
            }
            Mul(x, y) => {
                let mapped = |i: Nat| eval(s(i), env);
                let left = eval_subst(x, s, env);
                let right = eval_subst(y, s, env);
                calc! {
                    eval(subst(s, e), env) == eval(Expr::mul(subst(s, x), subst(s, y)), env)
                        => Eq::congr(Eq::congr(Eq::refl(Expr::eval), Expr::subst_mul(s, x, y)), Eq::refl(env));
                    _ == eval(subst(s, x), env) * eval(subst(s, y), env)
                        => Expr::eval_mul(subst(s, x), subst(s, y), env);
                    _ == eval(x, mapped) * eval(y, mapped)
                        => Eq::congr(Eq::congr(Eq::refl(Int::mul), left), right);
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_mul(x, y, mapped));
                }
            }
        }
    }
}
```
<!-- /sample -->

The variable branch identifies the value `eval(s(i), env)` directly,
and normalization checks the lambda application. It is the part worth
keeping visible in a shorter proof. The rest of this version shows how
to replace every computation hole by a registered equation or
congruence. The separate operator cases allow the reasons to differ.
