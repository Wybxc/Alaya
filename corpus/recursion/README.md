# Where does the induction hypothesis belong?

Read the nonempty case of `reverse_reverse` first. A singleton on the
right moves to the front by `reverse_append`. We then have two different
reasons for replacing the arguments of `append`. The singleton reverses
to itself. The tail is smaller, so we can reverse it twice.

| Place the reason | What the reader sees at that change |
| --- | --- |
| Before the chain | `Eq::lift(single, ih)` invites a look back at the exact claim. |
| In a block at the change | `let ih = reverse_reverse(tail)` separates the induction from its use. |
| At the changed argument | `Eq::lift(single, reverse_reverse(tail))` pairs the two reasons with the two terms in order. |

I prefer the last version here. The call names the exact smaller term,
occurs once and has no premises. The statement of `reverse_reverse` is
one line long. In [typing under a binder](../substitution/README.md)
the recursive call changes a context, a substitution and a term. There
a named judgment helps explain the new environment. These are design
judgments about the examples.

## Name the claim before calculating

Each induction claim has a visible type. This is helpful when looking
at the parameters that stay generalized. But the longest annotation
repeats both sides of associativity. For a shorter earlier comparison
see [the unannotated bindings](../congruence/structural.rs).

<!-- sample named closed -->
[named.rs](named.rs) · **Replayed without search**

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
                let ih: proof!(append(append(tail, ys), zs) == append(tail, append(ys, zs))) =
                    append_assoc(tail, ys, zs);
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
                let ih: proof!(reverse(append(tail, ys)) == append(reverse(ys), reverse(tail))) =
                    reverse_append(tail, ys);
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
                let ih: proof!(reverse(reverse(tail)) == tail) = reverse_reverse(tail);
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

## Put each recursive binding inside its row

The reason has a private context. One can add a local lemma here
without letting the next row depend on the new name. For these short
calls the braces and fresh names interrupt the sequence of equalities.

<!-- sample block closed -->
[block.rs](block.rs) · **Replayed without search**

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
                calc! {
                    append(append(xs, ys), zs) == append(cons(x, append(tail, ys)), zs)
                        => Eq::lift(List::cons_append(x, tail, ys));
                    _ == cons(x, append(append(tail, ys), zs))
                        => List::cons_append(x, append(tail, ys), zs);
                    _ == cons(x, append(tail, append(ys, zs))) => {
                        let ih = append_assoc(tail, ys, zs);
                        Eq::lift(ih)
                    };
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
                calc! {
                    reverse(append(xs, ys)) == reverse(cons(x, append(tail, ys)))
                        => Eq::lift(List::cons_append(x, tail, ys));
                    _ == append(reverse(append(tail, ys)), one)
                        => List::reverse_cons(x, append(tail, ys));
                    _ == append(append(reverse(ys), reverse(tail)), one) => {
                        let ih = reverse_append(tail, ys);
                        Eq::lift(ih)
                    };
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
                    _ == append(one, tail) => {
                        let ih = reverse_reverse(tail);
                        Eq::lift(single, ih)
                    };
                    _ == cons(x, append(nil(), tail)) => List::cons_append(x, nil(), tail);
                    _ == xs => Eq::lift(List::nil_append(tail));
                }
            }
        }
    }
}
```
<!-- /sample -->

## Call directly at the changed argument

The same smaller field is visible in every call. The singleton proof
still has a name. It has a separate mathematical purpose and three
steps of its own. Moving that whole calculation inside the argument
would make the outer sequence hard to follow.

<!-- sample at_use closed -->
[at_use.rs](at_use.rs) · **Replayed without search**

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
            Cons(x, tail) => calc! {
                append(append(xs, ys), zs) == append(cons(x, append(tail, ys)), zs)
                    => Eq::lift(List::cons_append(x, tail, ys));
                _ == cons(x, append(append(tail, ys), zs))
                    => List::cons_append(x, append(tail, ys), zs);
                _ == cons(x, append(tail, append(ys, zs)))
                    => Eq::lift(append_assoc(tail, ys, zs));
                _ == append(xs, append(ys, zs))
                    => Eq::symm(List::cons_append(x, tail, append(ys, zs)));
            },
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
                calc! {
                    reverse(append(xs, ys)) == reverse(cons(x, append(tail, ys)))
                        => Eq::lift(List::cons_append(x, tail, ys));
                    _ == append(reverse(append(tail, ys)), one)
                        => List::reverse_cons(x, append(tail, ys));
                    _ == append(append(reverse(ys), reverse(tail)), one)
                        => Eq::lift(reverse_append(tail, ys));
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
                    _ == append(one, tail) => Eq::lift(single, reverse_reverse(tail));
                    _ == cons(x, append(nil(), tail)) => List::cons_append(x, nil(), tail);
                    _ == xs => Eq::lift(List::nil_append(tail));
                }
            }
        }
    }
}
```
<!-- /sample -->

## Change only the guidance

This replaces the final computation of the singleton lemma by
`auto()`. The rewrite by `reverse_append` and the recursive call remain
explicit. The search-disabled run must fail at the one open edge.
One can restore the proof by writing `List::nil_append(one)`.

<!-- sample hole search -->
[hole.rs](hole.rs) · **Replayed with explicit holes**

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
            Cons(x, tail) => calc! {
                append(append(xs, ys), zs) == append(cons(x, append(tail, ys)), zs)
                    => Eq::lift(List::cons_append(x, tail, ys));
                _ == cons(x, append(append(tail, ys), zs))
                    => List::cons_append(x, append(tail, ys), zs);
                _ == cons(x, append(tail, append(ys, zs)))
                    => Eq::lift(append_assoc(tail, ys, zs));
                _ == append(xs, append(ys, zs))
                    => Eq::symm(List::cons_append(x, tail, append(ys, zs)));
            },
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
                calc! {
                    reverse(append(xs, ys)) == reverse(cons(x, append(tail, ys)))
                        => Eq::lift(List::cons_append(x, tail, ys));
                    _ == append(reverse(append(tail, ys)), one)
                        => List::reverse_cons(x, append(tail, ys));
                    _ == append(append(reverse(ys), reverse(tail)), one)
                        => Eq::lift(reverse_append(tail, ys));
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
                let single = calc! {
                    reverse(one) == append(reverse(nil()), one) => List::reverse_cons(x, nil());
                    _ == append(nil(), one) => Eq::lift(List::reverse_nil::<A>());
                    _ == one => auto();
                };
                calc! {
                    reverse(reverse(xs)) == reverse(append(reverse(tail), one))
                        => Eq::lift(List::reverse_cons(x, tail));
                    _ == append(reverse(one), reverse(reverse(tail)))
                        => reverse_append(reverse(tail), one);
                    _ == append(one, tail) => Eq::lift(single, reverse_reverse(tail));
                    _ == cons(x, append(nil(), tail)) => List::cons_append(x, nil(), tail);
                    _ == xs => Eq::lift(List::nil_append(tail));
                }
            }
        }
    }
}
```
<!-- /sample -->

## What can a local proof capture?

These small stress tests make the binder change visible. In both
versions `p` has a proof before the match. The local proof is for
*any* `q`. It can capture the tail, but must supply `hq` to the call.
Using `hp` instead fails the precondition even though the outer theorem
could be finished immediately by `hp`.

[controls/closure.rs](controls/closure.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod higher {
    #[decreases(xs)]
    pub fn reuse(xs: List<Int>, p: Prop, hp: proof!(p)) -> proof!(p) {
        match xs {
            Nil => hp,
            Cons(_, tail) => {
                let each: fn(q: Prop, hq: proof!(q)) -> proof!(q) = |q, hq| reuse(tail, q, hq);
                each(p, hp)
            }
        }
    }
}
```

[controls/lemma.rs](controls/lemma.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod higher {
    #[decreases(xs)]
    pub fn reuse(xs: List<Int>, p: Prop, hp: proof!(p)) -> proof!(p) {
        match xs {
            Nil => hp,
            Cons(_, tail) => {
                fn each(q: Prop, hq: proof!(q)) -> proof!(q) {
                    reuse(tail, q, hq)
                }
                each(p, hp)
            }
        }
    }
}
```

Here the recursive result is a whole package. No term of type `A` is
given a name. The caller could instead open the package with a pair
pattern to use its witness in a scoped logical argument.

[controls/package.rs](controls/package.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod packs {
    #[decreases(xs)]
    pub fn carry<A>(
        xs: List<A>,
        r: fn(A) -> Prop,
        found: exists!(a: A, r(a)),
    ) -> exists!(a: A, r(a)) {
        match xs {
            Nil => found,
            Cons(_, tail) => {
                let next = carry(tail, r, found);
                next
            }
        }
    }
}
```

The [checked book](../../CaptureBook.lean) installs all three controls
and the direct calculation. It changes the recursive argument under
the proof binder from `tail` to `xs` in a separate rejection test.

## What is fixed

Each file contains the same three declarations, including the private
helper, and runs separately against the same library. Changing the place
of a recursive call changes which facts are in scope. No style adds the
function being proved to its own permissions. An inline call uses the
ordinary invocation inside a local proof. Its result is available only
to its consumer. The declaration, selected constructor field and
preconditions remain mandatory.

[The executable controls](../../scripts/recursion.py) check the actual
library dependencies, the recursive calls and the source of each local
proof. [The Lean laws](../../Svr/Proof/Capture.lean) concern the two
readings of an application after lowering. They do not prove the Rust
parser correct. The checked forms are staged Rust, formatted with
rustfmt and compiled through the proof module.

For the direct calls, [whole-file replay](../../docs/expressions.md#a-whole-explicit-file)
also reconstructs every fixed derivation, including those of
`reverse_append`. Its proof is checked in the file. Clients see the two
public functions.
