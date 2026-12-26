# Preservation for a simply typed lambda calculus

For any context, a well-typed term keeps its type when it takes one
step. Induct on the term, generalizing the output term, context and
type. In the application case split on the reduction. A beta step uses
substitution. A step in either child uses induction on that child.

All five files include the same proof of simultaneous substitution,
printed here once. No file imports the old result. Compare the
[earlier proof with implicit premises](../../crates/examples/src/stlc.rs)
to see which mathematical information has moved into the text.

## Write the conclusions that change

<!-- sample claims closed -->
[claims.rs](claims.rs) · **Replayed without search**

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

    #[decreases(term)]
    pub fn preservation(
        term: Tm,
        out: Tm,
        ctx: List<Tp>,
        ty: Tp,
        ht: proof!(typed(ctx, term, ty)),
        reduces: proof!(step(term, out)),
    ) -> proof!(typed(ctx, out, ty)) {
        match term {
            Var(i) => False::elim(Step::no_var(reduces)),
            Abs(a, body) => {
                let (b, (arrow, hbody)) = Typing::abs_inv(ht);
                let (next, (inner, shape)) = Step::body(reduces);
                let ih: proof!(typed(cons(a, ctx), next, b)) = preservation(hbody, inner);
                let lam = Typing::abstract_term(ih);
                let original = Typing::cast_type(lam, Eq::symm(arrow));
                Typing::cast_term(original, Eq::symm(shape))
            }
            App(f, x) => {
                let (domain, (hf, hx)) = Typing::app_inv(ht);
                match Step::application(reduces) {
                    Beta(a, body, (redex, shape)) => {
                        let function = Typing::cast_term(hf, redex);
                        let (domain_eq, hbody) = Typing::arrow_inv(function);
                        let argument: proof!(typed(ctx, x, a)) = Typing::cast_type(hx, domain_eq);
                        let image = Typing::singleton(argument);
                        let beta: proof!(typed(ctx, sub(single(x), body), ty)) =
                            substitution(hbody, image);
                        Typing::cast_term(beta, Eq::symm(shape))
                    }
                    Function(g, (inner, shape)) => {
                        let ih: proof!(typed(ctx, g, arr(domain, ty))) = preservation(hf, inner);
                        let app = Typing::apply_term(ih, hx);
                        Typing::cast_term(app, Eq::symm(shape))
                    }
                    Argument(y, (inner, shape)) => {
                        let ih: proof!(typed(ctx, y, domain)) = preservation(hx, inner);
                        let app = Typing::apply_term(hf, ih);
                        Typing::cast_term(app, Eq::symm(shape))
                    }
                }
            }
        }
    }
}
```
<!-- /sample -->

The two applications of `preservation` near the end look similar.
The statements beside them explain the difference. One returns a
function of arrow type and the other returns an argument of the domain
type. In the beta branch, the important statement is the typing of the
body with a singleton substitution. In the helper, the lifted
environment explains why substitution crosses the binder.

The pattern `(domain, (hf, hx))` consists of a logical type witness
and two typing facts. In the reduction cases a pair like
`(inner, shape)` consists of two facts, the smaller step and the
equation for its surrounding term. These pairs are distinguished by
the proposition being eliminated.

## Put the changing values at the calls

<!-- sample calls closed -->
[calls.rs](calls.rs) · **Replayed without search**

```rust
#[decreases(term)]
pub fn preservation(
    term: Tm,
    out: Tm,
    ctx: List<Tp>,
    ty: Tp,
    ht: proof!(typed(ctx, term, ty)),
    reduces: proof!(step(term, out)),
) -> proof!(typed(ctx, out, ty)) {
    match term {
        Var(i) => False::elim(Step::no_var(i, out, reduces)),
        Abs(a, body) => {
            let (b, (arrow, hbody)) = Typing::abs_inv(ctx, a, body, ty, ht);
            let (next, (inner, shape)) = Step::body(a, body, out, reduces);
            let ih = preservation(body, next, cons(a, ctx), b, hbody, inner);
            let lam = Typing::abstract_term(ih);
            let original = Typing::cast_type(lam, Eq::symm(arrow));
            Typing::cast_term(original, Eq::symm(shape))
        }
        App(f, x) => {
            let (domain, (hf, hx)) = Typing::app_inv(ctx, f, x, ty, ht);
            match Step::application(f, x, out, reduces) {
                Beta(a, body, (redex, shape)) => {
                    let function = Typing::cast_term(hf, redex);
                    let (domain_eq, hbody) = Typing::arrow_inv(function);
                    let argument = Typing::cast_type(hx, domain_eq);
                    let image = Typing::singleton(argument);
                    let beta =
                        substitution(body, cons(a, ctx), ctx, single(x), ty, hbody, image);
                    Typing::cast_term(beta, Eq::symm(shape))
                }
                Function(g, (inner, shape)) => {
                    let ih = preservation(f, g, ctx, arr(domain, ty), hf, inner);
                    let app = Typing::apply_term(ih, hx);
                    Typing::cast_term(app, Eq::symm(shape))
                }
                Argument(y, (inner, shape)) => {
                    let ih = preservation(x, y, ctx, domain, hx, inner);
                    let app = Typing::apply_term(hf, ih);
                    Typing::cast_term(app, Eq::symm(shape))
                }
            }
        }
    }
}
```
<!-- /sample -->

Passing the term and context at each recursive call lets one see the
structurally smaller term and the extended context directly. Reading
the call to substitution requires knowing the order of its five
mathematical parameters. The administrative casts still use recovered
arguments.

## Pass only the facts

<!-- sample compact closed -->
[compact.rs](compact.rs) · **Replayed without search**

```rust
#[decreases(term)]
pub fn preservation(
    term: Tm,
    out: Tm,
    ctx: List<Tp>,
    ty: Tp,
    ht: proof!(typed(ctx, term, ty)),
    reduces: proof!(step(term, out)),
) -> proof!(typed(ctx, out, ty)) {
    match term {
        Var(i) => False::elim(Step::no_var(reduces)),
        Abs(a, body) => {
            let (b, (arrow, hbody)) = Typing::abs_inv(ht);
            let (next, (inner, shape)) = Step::body(reduces);
            let ih = preservation(hbody, inner);
            let lam = Typing::abstract_term(ih);
            let original = Typing::cast_type(lam, Eq::symm(arrow));
            Typing::cast_term(original, Eq::symm(shape))
        }
        App(f, x) => {
            let (domain, (hf, hx)) = Typing::app_inv(ht);
            match Step::application(reduces) {
                Beta(a, body, (redex, shape)) => {
                    let function = Typing::cast_term(hf, redex);
                    let (domain_eq, hbody) = Typing::arrow_inv(function);
                    let argument = Typing::cast_type(hx, domain_eq);
                    let image = Typing::singleton(argument);
                    let beta = substitution(hbody, image);
                    Typing::cast_term(beta, Eq::symm(shape))
                }
                Function(g, (inner, shape)) => {
                    let ih = preservation(hf, inner);
                    let app = Typing::apply_term(ih, hx);
                    Typing::cast_term(app, Eq::symm(shape))
                }
                Argument(y, (inner, shape)) => {
                    let ih = preservation(hx, inner);
                    let app = Typing::apply_term(hf, ih);
                    Typing::cast_term(app, Eq::symm(shape))
                }
            }
        }
    }
}
```
<!-- /sample -->

This is pleasantly short for the variable case. In the interesting
branches, too much has disappeared. The reader must remember the types
of `hf`, `hx` and the effect of `singleton`. The same three
induction calls and the same substitution are still checked.
The first three versions must have identical proof jobs, including all
assigned evidence, after identifying generated names by order and
erasing source sites. Their assembly certificates must agree too.

## Keep the beta argument local

<!-- sample block closed -->
[block.rs](block.rs) · **Replayed without search**

```rust
#[decreases(term)]
pub fn preservation(
    term: Tm,
    out: Tm,
    ctx: List<Tp>,
    ty: Tp,
    ht: proof!(typed(ctx, term, ty)),
    reduces: proof!(step(term, out)),
) -> proof!(typed(ctx, out, ty)) {
    match term {
        Var(i) => False::elim(Step::no_var(reduces)),
        Abs(a, body) => {
            let (b, (arrow, hbody)) = Typing::abs_inv(ht);
            let (next, (inner, shape)) = Step::body(reduces);
            let ih: proof!(typed(cons(a, ctx), next, b)) = preservation(hbody, inner);
            let lam = Typing::abstract_term(ih);
            let original = Typing::cast_type(lam, Eq::symm(arrow));
            Typing::cast_term(original, Eq::symm(shape))
        }
        App(f, x) => {
            let (domain, (hf, hx)) = Typing::app_inv(ht);
            match Step::application(reduces) {
                Beta(a, body, (redex, shape)) => {
                    let beta: proof!(typed(ctx, sub(single(x), body), ty)) = {
                        let function = Typing::cast_term(hf, redex);
                        let (domain_eq, hbody) = Typing::arrow_inv(function);
                        let argument: proof!(typed(ctx, x, a)) =
                            Typing::cast_type(hx, domain_eq);
                        substitution(hbody, Typing::singleton(argument))
                    };
                    Typing::cast_term(beta, Eq::symm(shape))
                }
                Function(g, (inner, shape)) => {
                    let ih: proof!(typed(ctx, g, arr(domain, ty))) = preservation(hf, inner);
                    let app = Typing::apply_term(ih, hx);
                    Typing::cast_term(app, Eq::symm(shape))
                }
                Argument(y, (inner, shape)) => {
                    let ih: proof!(typed(ctx, y, domain)) = preservation(hx, inner);
                    let app = Typing::apply_term(hf, ih);
                    Typing::cast_term(app, Eq::symm(shape))
                }
            }
        }
    }
}
```
<!-- /sample -->

My preference is this version. One can read the conclusion of the beta
block and the final change of term independently. The evidence about
the arrow and its domain remains inside the block. The two other arms
still show the exact types of the recursive results. This choice
trades a level of indentation for a smaller scope and a visible reason
for the application of substitution.

## Ask for one equality

<!-- sample hole search -->
[hole.rs](hole.rs) · **Replayed with explicit holes**

```rust
#[decreases(term)]
pub fn preservation(
    term: Tm,
    out: Tm,
    ctx: List<Tp>,
    ty: Tp,
    ht: proof!(typed(ctx, term, ty)),
    reduces: proof!(step(term, out)),
) -> proof!(typed(ctx, out, ty)) {
    match term {
        Var(i) => False::elim(Step::no_var(reduces)),
        Abs(a, body) => {
            let (b, (arrow, hbody)) = Typing::abs_inv(ht);
            let (next, (inner, shape)) = Step::body(reduces);
            let ih: proof!(typed(cons(a, ctx), next, b)) = preservation(hbody, inner);
            let lam = Typing::abstract_term(ih);
            let original = Typing::cast_type(lam, Eq::symm(arrow));
            Typing::cast_term(original, Eq::symm(shape))
        }
        App(f, x) => {
            let (domain, (hf, hx)) = Typing::app_inv(ht);
            match Step::application(reduces) {
                Beta(a, body, (redex, shape)) => {
                    let beta: proof!(typed(ctx, sub(single(x), body), ty)) = {
                        let function = Typing::cast_term(hf, redex);
                        let (domain_eq, hbody) = Typing::arrow_inv(function);
                        let argument: proof!(typed(ctx, x, a)) = Typing::cast_type(hx, auto());
                        substitution(hbody, Typing::singleton(argument))
                    };
                    Typing::cast_term(beta, Eq::symm(shape))
                }
                Function(g, (inner, shape)) => {
                    let ih: proof!(typed(ctx, g, arr(domain, ty))) = preservation(hf, inner);
                    let app = Typing::apply_term(ih, hx);
                    Typing::cast_term(app, Eq::symm(shape))
                }
                Argument(y, (inner, shape)) => {
                    let ih: proof!(typed(ctx, y, domain)) = preservation(hx, inner);
                    let app = Typing::apply_term(hf, ih);
                    Typing::cast_term(app, Eq::symm(shape))
                }
            }
        }
    }
}
```
<!-- /sample -->

Compare the beta block line by line. The single open job is the
equality between the recovered function domain and the annotation on
the lambda. The test compares that job with the type of `domain_eq`
and the surrounding obligations with the closed version. Since the
name already says exactly what is needed, I would keep the explicit
argument. The experiment illustrates the granularity of search.
