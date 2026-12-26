# Which judgment survives a binder?

[Corpus](../README.md) · [Preservation](../preservation/README.md) ·
[The complete pair of proofs](../../crates/examples/src/transport.rs)

A simultaneous substitution `sigma` sends each variable of `src` to
a term of the same type in `dst`. Applying it to any term of type `ty`
in `src` gives a term of type `ty` in `dst`.

Induct on the term. Under an abstraction extend both contexts by `a`
and lift `sigma` so the newly bound variable stays bound. Induction on
the body yields a typing judgment at the result type `b`. Rebuilding
the abstraction gives an arrow type. We have to identify both that
type and the rebuilt term with the ones in the statement.

## Show the rebuilt judgment

My preference is to write the intermediate propositions in the
abstraction case. Reading `lifted`, `under` and `lam` in order reveals
the entire argument under a binder. The two reasons in the last line
concern the term and the type, respectively. The image and application
annotations help establish the meaning of this notation the first time.

`transport(e, h)` proves `P` from `e : P == Q` and `h : Q`.
`Eq::lift` compares the required and available judgments in this order.
It consumes exactly the supplied equalities at the changing parts, from
left to right. There is no implicit choice of orientation.

<!-- sample judgments closed -->
[judgments.rs](judgments.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod lambda {
    #[decreases(term)]
    pub fn substitution(
        term: Tm,
        src: List<Tp>,
        dst: List<Tp>,
        sigma: fn(Nat) -> Tm,
        ty: Tp,
        ht: proof!(typed(src, term, ty)),
        hs: proof!(env(src, dst, sigma)),
    ) -> proof!(typed(dst, sub(sigma, term), ty)) {
        match term {
            Var(i) => {
                let image: proof!(typed(dst, sigma(i), ty)) =
                    Typing::image(hs, Typing::var_inv(ht));
                transport(Eq::lift(Tm::sub_var(sigma, i)), image)
            }
            Abs(a, body) => {
                let (b, (arrow, hbody)) = Typing::abs_inv(ht);
                let lifted: proof!(env(cons(a, src), cons(a, dst), up(sigma))) = Typing::lift(hs);
                let under: proof!(typed(cons(a, dst), sub(up(sigma), body), b)) =
                    substitution(hbody, lifted);
                let lam: proof!(typed(dst, abs(a, sub(up(sigma), body)), arr(a, b))) =
                    Typing::abstract_term(under);
                transport(Eq::lift(Tm::sub_abs(sigma, a, body), arrow), lam)
            }
            App(f, x) => {
                let (domain, (hf, hx)) = Typing::app_inv(ht);
                let left: proof!(typed(dst, sub(sigma, f), arr(domain, ty))) = substitution(hf, hs);
                let right: proof!(typed(dst, sub(sigma, x), domain)) = substitution(hx, hs);
                let app: proof!(typed(dst, app(sub(sigma, f), sub(sigma, x)), ty)) =
                    Typing::apply_term(left, right);
                transport(Eq::lift(Tm::sub_app(sigma, f, x)), app)
            }
        }
    }
}
```
<!-- /sample -->

## Name the proof without restating its conclusion

This saves space in the application case. It also leaves the reader to
look up what `Typing::abstract_term` returns and how that differs from
the goal. Compare the last two lines of `Abs` to the previous version.
The elaborated plans agree down to the supplied evidence after removing
locations and consistently renaming span-derived identifiers.

<!-- sample lift closed -->
[lift.rs](lift.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod lambda {
    #[decreases(term)]
    pub fn substitution(
        term: Tm,
        src: List<Tp>,
        dst: List<Tp>,
        sigma: fn(Nat) -> Tm,
        ty: Tp,
        ht: proof!(typed(src, term, ty)),
        hs: proof!(env(src, dst, sigma)),
    ) -> proof!(typed(dst, sub(sigma, term), ty)) {
        match term {
            Var(i) => {
                let image = Typing::image(hs, Typing::var_inv(ht));
                transport(Eq::lift(Tm::sub_var(sigma, i)), image)
            }
            Abs(a, body) => {
                let (b, (arrow, hbody)) = Typing::abs_inv(ht);
                let lifted: proof!(env(cons(a, src), cons(a, dst), up(sigma))) = Typing::lift(hs);
                let under: proof!(typed(cons(a, dst), sub(up(sigma), body), b)) =
                    substitution(hbody, lifted);
                let lam = Typing::abstract_term(under);
                transport(Eq::lift(Tm::sub_abs(sigma, a, body), arrow), lam)
            }
            App(f, x) => {
                let (domain, (hf, hx)) = Typing::app_inv(ht);
                let left: proof!(typed(dst, sub(sigma, f), arr(domain, ty))) = substitution(hf, hs);
                let right: proof!(typed(dst, sub(sigma, x), domain)) = substitution(hx, hs);
                let app = Typing::apply_term(left, right);
                transport(Eq::lift(Tm::sub_app(sigma, f, x)), app)
            }
        }
    }
}
```
<!-- /sample -->

## Name the two changes separately

The two specialized cast lemmas make the direction of each operation
visible in the name. This can be useful to a reader familiar with typing
rules. The final two reversals and the name `original` still leave a
question about which parts of the term are original. These casts are real
library dependencies. Both preceding proofs can omit them.

<!-- sample casts closed -->
[casts.rs](casts.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod lambda {
    #[decreases(term)]
    pub fn substitution(
        term: Tm,
        src: List<Tp>,
        dst: List<Tp>,
        sigma: fn(Nat) -> Tm,
        ty: Tp,
        ht: proof!(typed(src, term, ty)),
        hs: proof!(env(src, dst, sigma)),
    ) -> proof!(typed(dst, sub(sigma, term), ty)) {
        match term {
            Var(i) => {
                let image = Typing::image(hs, Typing::var_inv(ht));
                Typing::cast_term(image, Eq::symm(Tm::sub_var(sigma, i)))
            }
            Abs(a, body) => {
                let (b, (arrow, hbody)) = Typing::abs_inv(ht);
                let lifted: proof!(env(cons(a, src), cons(a, dst), up(sigma))) = Typing::lift(hs);
                let under: proof!(typed(cons(a, dst), sub(up(sigma), body), b)) =
                    substitution(hbody, lifted);
                let lam = Typing::abstract_term(under);
                let original = Typing::cast_type(lam, Eq::symm(arrow));
                Typing::cast_term(original, Eq::symm(Tm::sub_abs(sigma, a, body)))
            }
            App(f, x) => {
                let (domain, (hf, hx)) = Typing::app_inv(ht);
                let left: proof!(typed(dst, sub(sigma, f), arr(domain, ty))) = substitution(hf, hs);
                let right: proof!(typed(dst, sub(sigma, x), domain)) = substitution(hx, hs);
                let app = Typing::apply_term(left, right);
                Typing::cast_term(app, Eq::symm(Tm::sub_app(sigma, f, x)))
            }
        }
    }
}
```
<!-- /sample -->

## Spell out both equalities of propositions

A reader can verify exactly what changes at each step without knowing
the signature of a cast lemma. The first equality expands substitution
through the abstraction, the second uses `arrow`. The long repeated
terms compete with the lift and recursive step for attention. I would
use this layout to explain a disputed conversion. Joining the two
equations needs the actual transitivity rule.

<!-- sample rows closed -->
[rows.rs](rows.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod lambda {
    #[decreases(term)]
    pub fn substitution(
        term: Tm,
        src: List<Tp>,
        dst: List<Tp>,
        sigma: fn(Nat) -> Tm,
        ty: Tp,
        ht: proof!(typed(src, term, ty)),
        hs: proof!(env(src, dst, sigma)),
    ) -> proof!(typed(dst, sub(sigma, term), ty)) {
        match term {
            Var(i) => {
                let image = Typing::image(hs, Typing::var_inv(ht));
                transport(Eq::lift(Tm::sub_var(sigma, i)), image)
            }
            Abs(a, body) => {
                let (b, (arrow, hbody)) = Typing::abs_inv(ht);
                let lifted: proof!(env(cons(a, src), cons(a, dst), up(sigma))) = Typing::lift(hs);
                let under: proof!(typed(cons(a, dst), sub(up(sigma), body), b)) =
                    substitution(hbody, lifted);
                let lam = Typing::abstract_term(under);
                let conclusion = calc! {
                    typed(dst, sub(sigma, term), ty)
                        == typed(dst, abs(a, sub(up(sigma), body)), ty)
                        => Eq::lift(Tm::sub_abs(sigma, a, body));
                    _ == typed(dst, abs(a, sub(up(sigma), body)), arr(a, b)) => Eq::lift(arrow);
                };
                transport(conclusion, lam)
            }
            App(f, x) => {
                let (domain, (hf, hx)) = Typing::app_inv(ht);
                let left: proof!(typed(dst, sub(sigma, f), arr(domain, ty))) = substitution(hf, hs);
                let right: proof!(typed(dst, sub(sigma, x), domain)) = substitution(hx, hs);
                let app = Typing::apply_term(left, right);
                transport(Eq::lift(Tm::sub_app(sigma, f, x)), app)
            }
        }
    }
}
```
<!-- /sample -->

## Ask for just the arrow equality

Keep the same two rows and open only the equality `ty == arr(a, b)`.
That equality is already available as `arrow`. I would keep the name
in this proof. The example measures what can be changed independently.

<!-- sample hole search -->
[hole.rs](hole.rs) · **Replayed with explicit holes**

```rust
#[svr_proof::module]
pub mod lambda {
    #[decreases(term)]
    pub fn substitution(
        term: Tm,
        src: List<Tp>,
        dst: List<Tp>,
        sigma: fn(Nat) -> Tm,
        ty: Tp,
        ht: proof!(typed(src, term, ty)),
        hs: proof!(env(src, dst, sigma)),
    ) -> proof!(typed(dst, sub(sigma, term), ty)) {
        match term {
            Var(i) => {
                let image = Typing::image(hs, Typing::var_inv(ht));
                transport(Eq::lift(Tm::sub_var(sigma, i)), image)
            }
            Abs(a, body) => {
                let (b, (arrow, hbody)) = Typing::abs_inv(ht);
                let lifted: proof!(env(cons(a, src), cons(a, dst), up(sigma))) = Typing::lift(hs);
                let under: proof!(typed(cons(a, dst), sub(up(sigma), body), b)) =
                    substitution(hbody, lifted);
                let lam = Typing::abstract_term(under);
                let conclusion = calc! {
                    typed(dst, sub(sigma, term), ty)
                        == typed(dst, abs(a, sub(up(sigma), body)), ty)
                        => Eq::lift(Tm::sub_abs(sigma, a, body));
                    _ == typed(dst, abs(a, sub(up(sigma), body)), arr(a, b)) => Eq::lift(hole(ty == arr(a, b)));
                };
                transport(conclusion, lam)
            }
            App(f, x) => {
                let (domain, (hf, hx)) = Typing::app_inv(ht);
                let left: proof!(typed(dst, sub(sigma, f), arr(domain, ty))) = substitution(hf, hs);
                let right: proof!(typed(dst, sub(sigma, x), domain)) = substitution(hx, hs);
                let app = Typing::apply_term(left, right);
                transport(Eq::lift(Tm::sub_app(sigma, f, x)), app)
            }
        }
    }
}
```
<!-- /sample -->

## Checks

Run `lake env python3 scripts/styles.py substitution` after the
[corpus build](../README.md). All variants have the same public
signature, decreasing argument and STLC catalog. [The comparison](../../scripts/substitution.py)
checks actual use of the two casts and `Eq.trans` separately. The opening
of one hole changes only the second row's request. It cannot alter the
other judgments, their evidence or the assembly.

The [full example](../../crates/examples/src/transport.rs) continues from the
first proof to preservation. Its beta branch uses substitution on the
body. [TransportBook](../../TransportBook.lean) reconstructs both theorems
without the two cast rules or the registered equality transitivity rule.
The installed proof still uses the primitive logic of equality. Removing
a rule from a catalog and checking references in the installed theorem
are separate tests.
