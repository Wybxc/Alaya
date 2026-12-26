# A zero in the tree and a zero in the sum

The [Rust function](../../crates/runtime/src/simplifier.rs) discards a
right child of the form `Const(0)`. This page proves the equation used
at the [second step of the addition case](../simplifier/README.md).
It is worth seeing two claims separately.

* `right == Const(0)` describes the constructor and its payload.
* `eval(right, env) == 0` describes an integer. It follows from the
  first claim. The converse fails for `Var(0)` in an all-zero environment.
  [Lean checks that counterexample](../../Svr/Runtime/Smart.lean).

Each script below proves the same statement. A single
[verifier profile](../../Svr/Runtime/Smart.lean) supplies the equations
for the two possible trees and for evaluation. None of the registered
rules states the goal. The `if` is proof by cases, with one local
hypothesis for each arm. `other` says only that the tree differs from
`Const(0)`. It makes no claim about the integer.

## Show the transformations in order

<!-- sample direct closed -->
[direct.rs](direct.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod addition {
    pub fn value_sum(
        left: Expr,
        right: Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(smartAdd(left, right), env) == eval(left, env) + eval(right, env)) {
        #[given(literal, other)]
        if right == Const(0) {
            calc! {
                eval(smartAdd(left, right), env) == eval(smartAdd(left, Const(0)), env)
                    => Eq::lift(literal);
                _ == eval(left, env) => Eq::lift(Expr::drop_zero());
                _ == eval(left, env) + 0 => Eq::symm(Int::add_zero());
                _ == eval(left, env) + eval(Const(0), env)
                    => Eq::symm(Eq::lift(Expr::eval_const()));
                _ == eval(left, env) + eval(right, env)
                    => Eq::symm(Eq::lift(literal));
            }
        } else {
            calc! {
                eval(smartAdd(left, right), env) == eval(Add(left, right), env)
                    => Eq::lift(Expr::keep_add(other));
                _ == eval(left, env) + eval(right, env) => Expr::eval_add();
            }
        }
    }
}
```
<!-- /sample -->

I can read this from top to bottom, but both uses of `literal` do quite
different jobs. The first explains what the implementation returns.
The last takes me from the integer zero back to the value of the child.
The two nested symmetries make it easy to miss that change of subject.

## Give both claims a name

<!-- sample facts closed -->
[facts.rs](facts.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod addition {
    pub fn value_sum(
        left: Expr,
        right: Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(smartAdd(left, right), env) == eval(left, env) + eval(right, env)) {
        #[given(literal, other)]
        if right == Const(0) {
            let dropped: proof!(smartAdd(left, right) == left) = calc! {
                smartAdd(left, right) == smartAdd(left, Const(0)) => Eq::lift(literal);
                _ == left => Expr::drop_zero();
            };
            let vanished: proof!(eval(right, env) == 0) = calc! {
                eval(right, env) == eval(Const(0), env) => Eq::lift(literal);
                _ == 0 => Expr::eval_const();
            };
            calc! {
                eval(smartAdd(left, right), env) == eval(left, env) => Eq::lift(dropped);
                _ == eval(left, env) + 0 => Eq::symm(Int::add_zero());
                _ == eval(left, env) + eval(right, env) => Eq::lift(Eq::symm(vanished));
            }
        } else {
            calc! {
                eval(smartAdd(left, right), env) == eval(Add(left, right), env)
                    => Eq::lift(Expr::keep_add(other));
                _ == eval(left, env) + eval(right, env) => Expr::eval_add();
            }
        }
    }
}
```
<!-- /sample -->

The arithmetic argument now occupies just three lines. The two small
calculations above it explain the cases where `literal` matters.
The cost is that I have to look back to see the expression denoted by
`dropped`, even though its unfolding fits in one line.

## Keep the value observation local

<!-- sample smart_add closed -->
[smart_add.rs](../../crates/examples/src/smart_add.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod addition {
    pub fn value_sum(
        left: Expr,
        right: Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(smartAdd(left, right), env) == eval(left, env) + eval(right, env)) {
        #[given(literal, other)]
        if right == Const(0) {
            let vanished: proof!(eval(right, env) == 0) = calc! {
                eval(right, env) == eval(Const(0), env) => Eq::lift(literal);
                _ == 0 => Expr::eval_const();
            };
            calc! {
                eval(smartAdd(left, right), env) == eval(smartAdd(left, Const(0)), env)
                    => Eq::lift(literal);
                _ == eval(left, env) => Eq::lift(Expr::drop_zero());
                _ == eval(left, env) + 0 => Eq::symm(Int::add_zero());
                _ == eval(left, env) + eval(right, env) => Eq::lift(Eq::symm(vanished));
            }
        } else {
            calc! {
                eval(smartAdd(left, right), env) == eval(Add(left, right), env)
                    => Eq::lift(Expr::keep_add(other));
                _ == eval(left, env) + eval(right, env) => Expr::eval_add();
            }
        }
    }
}
```
<!-- /sample -->

This is my choice. The local statement `vanished` is the one-way
implication readers need. After it, I can follow the expression in the
left column until the final use of symmetry. Naming the other two
constructor steps buys less. The second arm has no arithmetic at all.

## Factor out a general fact

<!-- sample lemma closed -->
[lemma.rs](lemma.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod addition {
    pub fn value_sum(
        left: Expr,
        right: Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(smartAdd(left, right), env) == eval(left, env) + eval(right, env)) {
        fn value_of_zero(e: Expr, h: proof!(e == Const(0))) -> proof!(eval(e, env) == 0) {
            calc! {
                eval(e, env) == eval(Const(0), env) => Eq::lift(h);
                _ == 0 => Expr::eval_const();
            }
        }
        #[given(literal, other)]
        if right == Const(0) {
            calc! {
                eval(smartAdd(left, right), env) == eval(smartAdd(left, Const(0)), env)
                    => Eq::lift(literal);
                _ == eval(left, env) => Eq::lift(Expr::drop_zero());
                _ == eval(left, env) + 0 => Eq::symm(Int::add_zero());
                _ == eval(left, env) + eval(right, env)
                    => Eq::lift(Eq::symm(value_of_zero(literal)));
            }
        } else {
            calc! {
                eval(smartAdd(left, right), env) == eval(Add(left, right), env)
                    => Eq::lift(Expr::keep_add(other));
                _ == eval(left, env) + eval(right, env) => Expr::eval_add();
            }
        }
    }
}
```
<!-- /sample -->

The reference to `literal` selects the argument of `value_of_zero`
uniquely. The abstraction pays off if several branches encounter
different zero literals. In this proof I would keep the shorter scope
of `vanished`. It also spares the reader an extra quantified variable.

## Keep the layout and change one reason

<!-- sample leaf search -->
[leaf.rs](leaf.rs) · **Replayed with explicit holes**

```rust
#[svr_proof::module]
pub mod addition {
    pub fn value_sum(
        left: Expr,
        right: Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(smartAdd(left, right), env) == eval(left, env) + eval(right, env)) {
        #[given(literal, other)]
        if right == Const(0) {
            let vanished: proof!(eval(right, env) == 0) = calc! {
                eval(right, env) == eval(Const(0), env) => Eq::lift(literal);
                _ == 0 => auto();
            };
            calc! {
                eval(smartAdd(left, right), env) == eval(smartAdd(left, Const(0)), env)
                    => Eq::lift(literal);
                _ == eval(left, env) => Eq::lift(Expr::drop_zero());
                _ == eval(left, env) + 0 => Eq::symm(Int::add_zero());
                _ == eval(left, env) + eval(right, env) => Eq::lift(Eq::symm(vanished));
            }
        } else {
            calc! {
                eval(smartAdd(left, right), env) == eval(Add(left, right), env)
                    => Eq::lift(Expr::keep_add(other));
                _ == eval(left, env) + eval(right, env) => Expr::eval_add();
            }
        }
    }
}
```
<!-- /sample -->

Only the proof of `eval(Const(0), env) == 0` is open. The verifier
generates exactly that request. The other ten jobs and the assembly
are unchanged. In the first script, replacing the inner proof by
`Eq::symm(Eq::lift(auto()))` would leave several possible places for
the change. The elaborator refuses to guess. A named intermediate
equality fixes the location before any search.

## Replay

Run `lake env python3 scripts/styles.py zero` after building the proof tools.
All five scripts use the same eight library rules. The ninth available
rule registers induction for the expression family. No program uses
induction here. `direct`, `facts`, `smart_add` and `lemma` have 9, 13,
11 and 11 checked obligations with no holes. The [test](../../scripts/zero.py)
checks both branches, all intermediate facts, the library permissions
and the canonical evidence for the selected program.

The [implementation proof](../../Svr/Runtime/SmartProof.lean) supplies
the selected `smart_add` script as the provider of the public rule used
by the unmodified simplifier induction. A [two-provider test](../../docs/replay.md#replacing-the-proof-of-the-smart-constructor)
keeps the caller's evidence fixed and rechecks the dependency.

The [constructor spelling](../../docs/signatures.md#constructor-labels-in-patterns-and-terms)
works on registered data types. Qualifying the constructors in the
chosen proof preserves its whole program IR. The same comparison on
polymorphic list append preserves the plan up to source locations and
private names. These Rust tests exercise name resolution. Lean verifies
the resulting logical terms, the coverage and the resulting theorem.
