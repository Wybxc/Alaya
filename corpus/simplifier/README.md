# Which line justifies deleting zero?

The [runtime](../../crates/runtime/src/simplifier.rs) first simplifies both
children of an addition. If the **simplified right child** is `Const(0)`,
it returns the left child. Even `Add(Const(0), Const(0))` can trigger
this case in its parent. So induction on the children alone leaves a
question. Why does the value of the rebuilt expression equal the sum
of the two values?

Compare the five complete Rust sources below. They share the same theorem
ID, two arguments, equality and decreasing argument. The verifier starts
each in a fresh module with [these twelve rules](../../Svr/Runtime/Law.lean).
Every proof cites the evaluation of the smart constructor and induction.
The [execution refinement](../../Svr/Runtime/Refinement.lean) connects the
mathematical function used here to by-value execution. The verifier checks these functions
as proof programs. They have no runtime return values.

The [separate proof of the smart constructor](../zero/README.md)
shows why the crucial row holds, including the distinction between
literal and evaluated zero. Changing this provider leaves the reader
of the following scripts with exactly the same public equation.

## The original short proof

<!-- sample simplification legacy -->
[simplification.rs](../../crates/examples/src/simplification.rs) · **Legacy comparison, replayed with implicit search**

```rust
#[svr_proof::module]
pub mod simplification {
    #[theorem]
    #[decreases(e)]
    #[ensures(eval(simplify(e), env) == eval(e, env))]
    pub fn eval_simplify(e: Expr, env: fn(Nat) -> Int) {
        match e {
            Const(_) | Var(_) => {}
            Add(x, y) => {
                eval_simplify(x, env);
                eval_simplify(y, env);
                Expr::eval_smartAdd(simplify(x), simplify(y), env);
            }
            Mul(x, y) => {
                eval_simplify(x, env);
                eval_simplify(y, env);
            }
        }
    }
}
```
<!-- /sample -->

This is a useful outline. I can see the extra lemma in the addition arm.
I have to look it up to see its conclusion, and replay the automation
to find out how its conclusion connects to the two recursive calls.
The two empty arms cost one solver request each, as do the two nonempty
arms. The verifier rejects this version with search disabled.

## Put names on the induction hypotheses

<!-- sample named closed -->
[named.rs](named.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod simplification {
    #[decreases(e)]
    pub fn eval_simplify(
        e: Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(simplify(e), env) == eval(e, env)) {
        match e {
            Const(_) => Eq::lift(Expr::simplify_const()),
            Var(_) => Eq::lift(Expr::simplify_var()),
            Add(x, y) => {
                // smartAdd drops the right child when its simplified form is Const(0).
                let left = simplify(x);
                let right = simplify(y);
                let left_preserved = eval_simplify(x, env);
                let right_preserved = eval_simplify(y, env);
                calc! {
                    eval(simplify(e), env) == eval(Expr::smartAdd(left, right), env)
                        => Eq::lift(Expr::simplify_add());
                    _ == eval(left, env) + eval(right, env)
                        => Expr::eval_smartAdd();
                    _ == eval(x, env) + eval(y, env)
                        => Eq::lift(left_preserved, right_preserved);
                    _ == eval(e, env) => Eq::symm(Expr::eval_add());
                }
            }
            Mul(x, y) => {
                let left = simplify(x);
                let right = simplify(y);
                let left_preserved = eval_simplify(x, env);
                let right_preserved = eval_simplify(y, env);
                calc! {
                    eval(simplify(e), env) == eval(Expr::mul(left, right), env)
                        => Eq::lift(Expr::simplify_mul());
                    _ == eval(left, env) * eval(right, env)
                        => Expr::eval_mul();
                    _ == eval(x, env) * eval(y, env)
                        => Eq::lift(left_preserved, right_preserved);
                    _ == eval(e, env) => Eq::symm(Expr::eval_mul());
                }
            }
        }
    }
}
```
<!-- /sample -->

Now the two operations on values sit on adjacent lines. First the smart
constructor gives a sum, then we replace each summand by induction. The
parallel lines for multiplication help isolate the one interesting
difference. Four bindings before each calculation make the role of
each child explicit. We only read each proof name once.

## Spell out every argument

<!-- sample all closed -->
[all.rs](all.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod simplification {
    #[decreases(e)]
    pub fn eval_simplify(
        e: Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(simplify(e), env) == eval(e, env)) {
        match e {
            Const(n) => Eq::lift(Expr::simplify_const(n)),
            Var(i) => Eq::lift(Expr::simplify_var(i)),
            Add(x, y) => {
                // smartAdd drops the right child when its simplified form is Const(0).
                let left = simplify(x);
                let right = simplify(y);
                calc! {
                    eval(simplify(e), env) == eval(Expr::smartAdd(left, right), env)
                        => Eq::lift(Expr::simplify_add(x, y));
                    _ == eval(left, env) + eval(right, env)
                        => Expr::eval_smartAdd(left, right, env);
                    _ == eval(x, env) + eval(y, env)
                        => Eq::lift(eval_simplify(x, env), eval_simplify(y, env));
                    _ == eval(e, env) => Eq::symm(Expr::eval_add(x, y, env));
                }
            }
            Mul(x, y) => {
                let left = simplify(x);
                let right = simplify(y);
                calc! {
                    eval(simplify(e), env) == eval(Expr::mul(left, right), env)
                        => Eq::lift(Expr::simplify_mul(x, y));
                    _ == eval(left, env) * eval(right, env)
                        => Expr::eval_mul(left, right, env);
                    _ == eval(x, env) * eval(y, env)
                        => Eq::lift(eval_simplify(x, env), eval_simplify(y, env));
                    _ == eval(e, env) => Eq::symm(Expr::eval_mul(x, y, env));
                }
            }
        }
    }
}
```
<!-- /sample -->

This keeps the calls next to the change they justify. It also repeats
`left, right, env` immediately after the same three arguments occur in
the equation. Compare that row and the last row with the next version.

## Prefer a visible equation and the reason at its point of use

<!-- sample simplify_law closed -->
[simplify_law.rs](../../crates/examples/src/simplify_law.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod simplification {
    #[decreases(e)]
    pub fn eval_simplify(
        e: Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(simplify(e), env) == eval(e, env)) {
        match e {
            Const(_) => Eq::lift(Expr::simplify_const()),
            Var(_) => Eq::lift(Expr::simplify_var()),
            Add(x, y) => {
                // smartAdd drops the right child when its simplified form is Const(0).
                let left = simplify(x);
                let right = simplify(y);
                calc! {
                    eval(simplify(e), env) == eval(Expr::smartAdd(left, right), env)
                        => Eq::lift(Expr::simplify_add());
                    _ == eval(left, env) + eval(right, env)
                        => Expr::eval_smartAdd();
                    _ == eval(x, env) + eval(y, env)
                        => Eq::lift(eval_simplify(x, env), eval_simplify(y, env));
                    _ == eval(e, env) => Eq::symm(Expr::eval_add());
                }
            }
            Mul(x, y) => {
                let left = simplify(x);
                let right = simplify(y);
                calc! {
                    eval(simplify(e), env) == eval(Expr::mul(left, right), env)
                        => Eq::lift(Expr::simplify_mul());
                    _ == eval(left, env) * eval(right, env)
                        => Expr::eval_mul();
                    _ == eval(x, env) * eval(y, env)
                        => Eq::lift(eval_simplify(x, env), eval_simplify(y, env));
                    _ == eval(e, env) => Eq::symm(Expr::eval_mul());
                }
            }
        }
    }
}
```
<!-- /sample -->

Here I would keep `x`, `y` and `env` on the recursive calls. They tell
us what gets smaller and what stays fixed. I would drop the arguments
to `Expr::eval_smartAdd`. Its row already states the instance, including
the two **simplified** operands. The empty argument list on a selected
lemma uses deterministic matching. Every right-hand side is checked.
The previous and this version generate byte-identical plans, including
the actual proofs, permissions, locations and assembly.

## Keep that layout and automate only leaves

<!-- sample leaves search -->
[leaves.rs](leaves.rs) · **Replayed with explicit holes**

```rust
#[svr_proof::module]
pub mod simplification {
    #[decreases(e)]
    pub fn eval_simplify(
        e: Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(simplify(e), env) == eval(e, env)) {
        match e {
            Const(_) => auto(),
            Var(_) => auto(),
            Add(x, y) => {
                // smartAdd drops the right child when its simplified form is Const(0).
                let left = simplify(x);
                let right = simplify(y);
                calc! {
                    eval(simplify(e), env) == eval(Expr::smartAdd(left, right), env)
                        => Eq::lift(Expr::simplify_add());
                    _ == eval(left, env) + eval(right, env)
                        => Expr::eval_smartAdd();
                    _ == eval(x, env) + eval(y, env)
                        => Eq::lift(eval_simplify(x, env), eval_simplify(y, env));
                    _ == eval(e, env) => Eq::symm(Expr::eval_add());
                }
            }
            Mul(x, y) => {
                let left = simplify(x);
                let right = simplify(y);
                calc! {
                    eval(simplify(e), env) == eval(Expr::mul(left, right), env)
                        => Eq::lift(Expr::simplify_mul());
                    _ == eval(left, env) * eval(right, env)
                        => Expr::eval_mul();
                    _ == eval(x, env) * eval(y, env)
                        => Eq::lift(eval_simplify(x, env), eval_simplify(y, env));
                    _ == eval(e, env) => Eq::symm(Expr::eval_mul());
                }
            }
        }
    }
}
```
<!-- /sample -->

The two `auto()` calls are visible, local requests. This is reasonable
when a team treats constructor equations as routine. Here I prefer
the two short `Eq::lift` calls. They also explain why the proof needs
no calculation of a variable's value. The search script uses two
additional equations, for evaluating constants and variables.

## What changes in replay

| Script | Obligations | Search requests | Actual library rules |
| --- | ---: | ---: | ---: |
| Original | 4 | 4 implicit | 11 |
| Named hypotheses | 12 | 0 | 10 |
| Every argument | 16 | 0 | 10 |
| At point of use | 16 | 0 | 10 |
| Automate leaves | 16 | 2 explicit | 12 |

The four extra obligations in the point-of-use version come from checking
the four recursive subexpressions as local proof blocks. With named
hypotheses those calls directly extend the continuation. The public law
is unchanged. Changing just the two leaf reasons leaves the other 14
jobs and the assembly unchanged. The upper bound is fixed independently.
Search gets a smaller list of constructor equations. The cut and
induction rules remain available to the planner.

Run `lake env python3 scripts/styles.py simplifier` after building the
proof tools. The [controls](../../scripts/simplifier.py) compare against
the preserved declaration, re-elaborate both workspace examples and
reject a wrong constructor, a wrong reason, a skipped transformation,
swapped children, a variable from another branch, a non-decreasing
unused call and withdrawn permissions. The comparison of Rust sources
to generated plans is an executable test. The Lean policy lemmas
characterize rule membership. Neither proves the Rust parser correct.
