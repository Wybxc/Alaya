# What changes when a variable is replaced?

In the program `eval(subst(s, e), env)`, each variable has been
replaced by a tree. In `eval(e, mapped)`, the tree stays fixed and
each variable gets a new value. It suffices that both ways agree on
one arbitrary variable.

The private lemma takes that agreement as an ordinary proof parameter.

```rust
variables: fn(i: Nat) -> proof!(eval(s(i), env) == mapped(i))
```

Each recursive call must pass it. The public proof chooses
`mapped = |i| eval(s(i), env)` and proves the premise by beta conversion.
The choice of environment is visible at the end. Compare the
[direct induction](../environment/README.md) if this is the only
environment you ever need.

## Hold the evidence fixed

In the addition case the two applications on this row have **different**
subjects. Read it in each of the next three files.

```rust
_ == eval(x, mapped) + eval(y, mapped)
    => Eq::lift(
        eval_with(x, .., variables),
        eval_with(y, .., variables),
    );
```

### Repeat all inputs

This makes the invariant clear even when the reader starts in a branch.
The same substitution and both environments appear four times, which
puts distance between the changing subject and the premise.

<!-- sample full closed -->
[full.rs](full.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod substitution {
    #[decreases(e)]
    fn eval_with(
        e: Expr,
        s: fn(Nat) -> Expr,
        env: fn(Nat) -> Int,
        mapped: fn(Nat) -> Int,
        variables: fn(i: Nat) -> proof!(eval(s(i), env) == mapped(i)),
    ) -> proof!(eval(subst(s, e), env) == eval(e, mapped)) {
        match e {
            Const(n) => calc! {
                eval(subst(s, e), env) == eval(e, env) => Eq::lift(Expr::subst_const());
                _ == n => Expr::eval_const();
                _ == eval(e, mapped) => Eq::symm(Expr::eval_const());
            },
            Var(i) => calc! {
                eval(subst(s, e), env) == eval(s(i), env) => Eq::lift(Expr::subst_var());
                _ == mapped(i) => variables(i);
                _ == eval(e, mapped) => Eq::symm(Expr::eval_var());
            },
            Add(x, y) => {
                let left = subst(s, x);
                let right = subst(s, y);
                calc! {
                    eval(subst(s, e), env) == eval(Add(left, right), env)
                        => Eq::lift(Expr::subst_add());
                    _ == eval(left, env) + eval(right, env) => Expr::eval_add();
                    _ == eval(x, mapped) + eval(y, mapped)
                        => Eq::lift(
                            eval_with(x, s, env, mapped, variables),
                            eval_with(y, s, env, mapped, variables),
                        );
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_add());
                }
            }
            Mul(x, y) => {
                let left = subst(s, x);
                let right = subst(s, y);
                calc! {
                    eval(subst(s, e), env) == eval(Mul(left, right), env)
                        => Eq::lift(Expr::subst_mul());
                    _ == eval(left, env) * eval(right, env) => Expr::eval_mul();
                    _ == eval(x, mapped) * eval(y, mapped)
                        => Eq::lift(
                            eval_with(x, s, env, mapped, variables),
                            eval_with(y, s, env, mapped, variables),
                        );
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_mul());
                }
            }
        }
    }

    pub fn eval_subst(
        e: Expr,
        s: fn(Nat) -> Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(subst(s, e), env) == eval(e, |i| eval(s(i), env))) {
        let mapped = |i: Nat| eval(s(i), env);
        eval_with(e, s, env, mapped, |i| Eq::beta())
    }
}
```
<!-- /sample -->

### Keep the changing subjects

Here `..` copies the three unchanged mathematical parameters from the
active recursive declaration. The proof argument remains visible, as
do the two smaller trees. This is the version we use in the
[implementation proof](../../TransformProof.lean). In the shorter
[direct induction](../eval_subst/README.md) the same convention saves
only two short names, and I prefer to keep them there.

<!-- sample substitution_law closed -->
[substitution_law.rs](../../crates/examples/src/substitution_law.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod substitution {
    #[decreases(e)]
    fn eval_with(
        e: Expr,
        s: fn(Nat) -> Expr,
        env: fn(Nat) -> Int,
        mapped: fn(Nat) -> Int,
        variables: fn(i: Nat) -> proof!(eval(s(i), env) == mapped(i)),
    ) -> proof!(eval(subst(s, e), env) == eval(e, mapped)) {
        match e {
            Const(n) => calc! {
                eval(subst(s, e), env) == eval(e, env) => Eq::lift(Expr::subst_const());
                _ == n => Expr::eval_const();
                _ == eval(e, mapped) => Eq::symm(Expr::eval_const());
            },
            Var(i) => calc! {
                eval(subst(s, e), env) == eval(s(i), env) => Eq::lift(Expr::subst_var());
                _ == mapped(i) => variables(i);
                _ == eval(e, mapped) => Eq::symm(Expr::eval_var());
            },
            Add(x, y) => {
                let left = subst(s, x);
                let right = subst(s, y);
                calc! {
                    eval(subst(s, e), env) == eval(Add(left, right), env)
                        => Eq::lift(Expr::subst_add());
                    _ == eval(left, env) + eval(right, env) => Expr::eval_add();
                    _ == eval(x, mapped) + eval(y, mapped)
                        => Eq::lift(
                            eval_with(x, .., variables),
                            eval_with(y, .., variables),
                        );
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_add());
                }
            }
            Mul(x, y) => {
                let left = subst(s, x);
                let right = subst(s, y);
                calc! {
                    eval(subst(s, e), env) == eval(Mul(left, right), env)
                        => Eq::lift(Expr::subst_mul());
                    _ == eval(left, env) * eval(right, env) => Expr::eval_mul();
                    _ == eval(x, mapped) * eval(y, mapped)
                        => Eq::lift(
                            eval_with(x, .., variables),
                            eval_with(y, .., variables),
                        );
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_mul());
                }
            }
        }
    }

    pub fn eval_subst(
        e: Expr,
        s: fn(Nat) -> Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(subst(s, e), env) == eval(e, |i| eval(s(i), env))) {
        let mapped = |i: Nat| eval(s(i), env);
        eval_with(e, s, env, mapped, |i| Eq::beta())
    }
}
```
<!-- /sample -->

### Recover all mathematical inputs

The two calls now look the same. Their expected equalities determine
different arguments. A reader must look at the preceding and following
terms and know the order in which `Eq::lift` consumes reasons. This
version is useful for testing deterministic inference, but I would keep
the subjects in the source.

<!-- sample recovered closed -->
[recovered.rs](recovered.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod substitution {
    #[decreases(e)]
    fn eval_with(
        e: Expr,
        s: fn(Nat) -> Expr,
        env: fn(Nat) -> Int,
        mapped: fn(Nat) -> Int,
        variables: fn(i: Nat) -> proof!(eval(s(i), env) == mapped(i)),
    ) -> proof!(eval(subst(s, e), env) == eval(e, mapped)) {
        match e {
            Const(n) => calc! {
                eval(subst(s, e), env) == eval(e, env) => Eq::lift(Expr::subst_const());
                _ == n => Expr::eval_const();
                _ == eval(e, mapped) => Eq::symm(Expr::eval_const());
            },
            Var(i) => calc! {
                eval(subst(s, e), env) == eval(s(i), env) => Eq::lift(Expr::subst_var());
                _ == mapped(i) => variables(i);
                _ == eval(e, mapped) => Eq::symm(Expr::eval_var());
            },
            Add(x, y) => {
                let left = subst(s, x);
                let right = subst(s, y);
                calc! {
                    eval(subst(s, e), env) == eval(Add(left, right), env)
                        => Eq::lift(Expr::subst_add());
                    _ == eval(left, env) + eval(right, env) => Expr::eval_add();
                    _ == eval(x, mapped) + eval(y, mapped)
                        => Eq::lift(
                            eval_with(variables),
                            eval_with(variables),
                        );
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_add());
                }
            }
            Mul(x, y) => {
                let left = subst(s, x);
                let right = subst(s, y);
                calc! {
                    eval(subst(s, e), env) == eval(Mul(left, right), env)
                        => Eq::lift(Expr::subst_mul());
                    _ == eval(left, env) * eval(right, env) => Expr::eval_mul();
                    _ == eval(x, mapped) * eval(y, mapped)
                        => Eq::lift(
                            eval_with(variables),
                            eval_with(variables),
                        );
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_mul());
                }
            }
        }
    }

    pub fn eval_subst(
        e: Expr,
        s: fn(Nat) -> Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(subst(s, e), env) == eval(e, |i| eval(s(i), env))) {
        let mapped = |i: Nat| eval(s(i), env);
        eval_with(e, s, env, mapped, |i| Eq::beta())
    }
}
```
<!-- /sample -->

### Name both recursive results first

Reading down from the match makes the induction especially easy to
spot. Reading down the calculation requires looking back at two names.
The results are in scope across the whole calculation. The preceding
versions give them only to the step that consumes them.

<!-- sample named closed -->
[named.rs](named.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod substitution {
    #[decreases(e)]
    fn eval_with(
        e: Expr,
        s: fn(Nat) -> Expr,
        env: fn(Nat) -> Int,
        mapped: fn(Nat) -> Int,
        variables: fn(i: Nat) -> proof!(eval(s(i), env) == mapped(i)),
    ) -> proof!(eval(subst(s, e), env) == eval(e, mapped)) {
        match e {
            Const(n) => calc! {
                eval(subst(s, e), env) == eval(e, env) => Eq::lift(Expr::subst_const());
                _ == n => Expr::eval_const();
                _ == eval(e, mapped) => Eq::symm(Expr::eval_const());
            },
            Var(i) => calc! {
                eval(subst(s, e), env) == eval(s(i), env) => Eq::lift(Expr::subst_var());
                _ == mapped(i) => variables(i);
                _ == eval(e, mapped) => Eq::symm(Expr::eval_var());
            },
            Add(x, y) => {
                let left = subst(s, x);
                let right = subst(s, y);
                let on_x = eval_with(x, .., variables);
                let on_y = eval_with(y, .., variables);
                calc! {
                    eval(subst(s, e), env) == eval(Add(left, right), env)
                        => Eq::lift(Expr::subst_add());
                    _ == eval(left, env) + eval(right, env) => Expr::eval_add();
                    _ == eval(x, mapped) + eval(y, mapped)
                        => Eq::lift(on_x, on_y);
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_add());
                }
            }
            Mul(x, y) => {
                let left = subst(s, x);
                let right = subst(s, y);
                let on_x = eval_with(x, .., variables);
                let on_y = eval_with(y, .., variables);
                calc! {
                    eval(subst(s, e), env) == eval(Mul(left, right), env)
                        => Eq::lift(Expr::subst_mul());
                    _ == eval(left, env) * eval(right, env) => Expr::eval_mul();
                    _ == eval(x, mapped) * eval(y, mapped)
                        => Eq::lift(on_x, on_y);
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_mul());
                }
            }
        }
    }

    pub fn eval_subst(
        e: Expr,
        s: fn(Nat) -> Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(subst(s, e), env) == eval(e, |i| eval(s(i), env))) {
        let mapped = |i: Nat| eval(s(i), env);
        eval_with(e, s, env, mapped, |i| Eq::beta())
    }
}
```
<!-- /sample -->

## Change one proof request

Keep the argument layout of the selected version and ask for one
equation on constants. The variable case, both recursive steps and the
final proof of the environment premise remain explicit.

<!-- sample hole search -->
[hole.rs](hole.rs) · **Replayed with explicit holes**

```rust
#[svr_proof::module]
pub mod substitution {
    #[decreases(e)]
    fn eval_with(
        e: Expr,
        s: fn(Nat) -> Expr,
        env: fn(Nat) -> Int,
        mapped: fn(Nat) -> Int,
        variables: fn(i: Nat) -> proof!(eval(s(i), env) == mapped(i)),
    ) -> proof!(eval(subst(s, e), env) == eval(e, mapped)) {
        match e {
            Const(n) => calc! {
                eval(subst(s, e), env) == eval(e, env) => Eq::lift(Expr::subst_const());
                _ == n => auto();
                _ == eval(e, mapped) => Eq::symm(Expr::eval_const());
            },
            Var(i) => calc! {
                eval(subst(s, e), env) == eval(s(i), env) => Eq::lift(Expr::subst_var());
                _ == mapped(i) => variables(i);
                _ == eval(e, mapped) => Eq::symm(Expr::eval_var());
            },
            Add(x, y) => {
                let left = subst(s, x);
                let right = subst(s, y);
                calc! {
                    eval(subst(s, e), env) == eval(Add(left, right), env)
                        => Eq::lift(Expr::subst_add());
                    _ == eval(left, env) + eval(right, env) => Expr::eval_add();
                    _ == eval(x, mapped) + eval(y, mapped)
                        => Eq::lift(
                            eval_with(x, .., variables),
                            eval_with(y, .., variables),
                        );
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_add());
                }
            }
            Mul(x, y) => {
                let left = subst(s, x);
                let right = subst(s, y);
                calc! {
                    eval(subst(s, e), env) == eval(Mul(left, right), env)
                        => Eq::lift(Expr::subst_mul());
                    _ == eval(left, env) * eval(right, env) => Expr::eval_mul();
                    _ == eval(x, mapped) * eval(y, mapped)
                        => Eq::lift(
                            eval_with(x, .., variables),
                            eval_with(y, .., variables),
                        );
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_mul());
                }
            }
        }
    }

    pub fn eval_subst(
        e: Expr,
        s: fn(Nat) -> Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(subst(s, e), env) == eval(e, |i| eval(s(i), env))) {
        let mapped = |i: Nat| eval(s(i), env);
        eval_with(e, s, env, mapped, |i| Eq::beta())
    }
}
```
<!-- /sample -->

## What is compared

All five files have the same two signatures, single public export
and initial eleven-rule profile. The first three use different
elaboration paths. Their layout deliberately keeps both recursive calls
at the same source positions, giving identical program IR, jobs and
canonical proof bytes. A change in a source position can change a
private obligation name. The named version requires 22 helper jobs
instead of 26 because it binds results directly, without a separate
local postcondition for each inline call. The public proof has one job
in each case. These counts check the elaboration. Our reading preference
has no user-study evidence.

Writing `infer()` in place of `x` also works on this particular row.
It hides which child changes. A gap and a constraint play different
roles even here. The [forwarding lemmas](../../Svr/Proof/Forward.lean)
show that filling the gap is equivalent to spelling the skipped names
in a fresh lexical scope. They start after any constraint on the
subject has been resolved.

[Executable checks](../../scripts/variables.py) compare the two Rust
entry points, the planner and isolated replay. The [module
theorems](../../docs/expressions.md#a-whole-explicit-file) start from
the fixed IR. They do not model the choice of Rust layout or prove the
Rust elaborator correct.
