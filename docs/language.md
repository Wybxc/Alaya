# Writing a checked proof module

Use the `alaya` crate with its `language` feature. An inline proof module
can share a file with other Rust items. Each module has its own scope.
Import `Alaya.Language` in Lean to use the independent reviewer.
The [first proof in the steps module](../examples/proofs/src/steps.rs)
uses transitivity twice. Put this in `src/lib.rs` and run
`cargo alaya --lib --no-search` with the standard library.

```rust
#[alaya::module]
pub mod steps {
    pub fn chain(
        a: Int,
        b: Int,
        c: Int,
        d: Int,
        ab: proof!(a <= b),
        bc: proof!(b <= c),
        cd: proof!(c <= d),
    ) -> proof!(a <= d) {
        let ac = ab.trans(bc);
        ac.trans(cd)
    }
}
```

The macro captures the source in `steps::BOOK`. Call
`BOOK.lower(&profile, &imports)` to build the program. Supply a verifier-owned
profile, linked declarations and a fixed expected law to the reviewer.
The host can implement `Solver::propose`. A cache hit is another proposal.
The Lean planner still checks each obligation, including unused assertions.
The [mathematical front end](../crates/alaya-elab/src/math.rs) also serves
`#[logic]` and `#[goal]`. All three forms share types, operators, name
resolution, binders and term elaboration. The [feature list](rust.md#what-the-attributes-generate)
explains how to use only descriptors or only the typed Rust API.

The [resource proof mode](proof-mode.md) adds an optional `bi` profile.
It supports spatial entailments, wands, quantified assertions and scoped
proofs that consume particular resource occurrences. In executable Rust,
[`proof!`](proof-mode.md#frame-a-rust-call) can also frame a concrete
call without selecting this profile.

For language design, the [target proof corpus](target-proofs/README.md)
compares proposed mathematical, spatial and program proofs. The
[comparison with current support](styles.md#target-proofs-and-current-support)
links them to runnable projects.

## Connectives

Write `proof!(a < c && b < c)`, `proof!(p || q)` and `proof!(!p ==> r)`.
Negation means implication to `False`. Implication binds more loosely
than `||` and associates to the right. For example, `p ==> q ==> r`
means `p ==> (q ==> r)`. Parentheses can change this grouping. These
forms also work under binders, in `exists!` and in `assert!` claims.

The same implication syntax works inside [contract clauses](programs/pure.md).
A mathematical clause uses `Imp`. A clause on an executable function
goes through rustc as a boolean predicate. The extra punctuation is local
to the enclosing attribute or macro. In a Rust expression outside those
delimiters, use the ordinary mathematical function `Imp(p, q)`.

## Name a predicate

Declare a mathematical function next to a proof. List the functions the
proof uses in `definitions(...)`, with dependencies first.

```rust
#[alaya::logic]
pub fn below(x: Int, bound: Int) -> Prop {
    x <= bound
}

#[alaya::module(definitions(below))]
pub mod bounds {
    pub fn from_le(a: Int, b: Int, h: proof!(a <= b)) -> proof!(below(a, b)) {
        unfold(below, h)
    }
}
```

Here `unfold` takes the proposition from the return type. Lean checks that
the evidence proves the body of `below` at `a` and `b`. The
[complete example](../examples/proofs/examples/definitions.rs) also
defines `bounded` in terms of `below`. Its proof supplies a pair of
proofs with `unfold(bounded, (left, right))`. Run it with
`cargo alaya --manifest-path examples/proofs/Cargo.toml --example definitions --no-search`.

The list contains Rust paths. A proof formula uses each definition's logical
name, even if a Rust `use` renamed the path. A [pure Rust contract](programs/pure.md#share-a-predicate-with-a-proof)
can refer to the same predicate by its Rust path in `#[requires]` or
`#[ensures]`. A `#[goal]` only describes a
statement. To use a lemma, supply its proof or import a checked law.

## Local definitions and methods

Inside a proof module or a proof block, use a private `#[logic] fn`
for an abbreviation. It can have its own type parameters.

```rust
#[logic]
fn singleton<A>(x: A) -> List<A> {
    cons(x, nil())
}

pub fn prepend<A>(x: A, xs: List<A>) -> proof!(singleton(x).append(xs) == cons(x, xs)) {
    calc! {
        singleton(x).append(xs) == cons(x, nil().append(xs)) by List::cons_append();
        _ == cons(x, xs) by List::nil_append();
    }
}
```

Each body is one mathematical expression over its parameters and earlier
definitions. Pass any surrounding values explicitly. Fully apply the
abbreviation at each use. The elaborator checks even unused declarations,
substitutes arguments without capturing variables, and exports the expanded
statement. The local name adds no constant or rule to the interface.
Inside a proof module, use `#[logic] pub fn` to give the definition
a public name. Imports retain the typed body, so clients can use
`unfold(h)` on evidence of the defined proposition and `fold(p)` when
the goal names it. The same equations are available when the value
is a [spatial assertion](proof-mode.md#induct-on-data-while-keeping-a-frame).
A definition can recurse by matching a list and calling itself on its
tail. An induction proof using the definition checks its own decreasing
argument separately. A standalone `#[alaya::logic]` item can also provide
a definition through an explicit `definitions(...)` list.

For a receiver of sort `List<A>`, `xs.append(ys)` selects the catalog
constant `List.append`. Its first argument must have that sort. The same
type inference checks `List::append(xs, ys)`. Give the qualified name if
the receiver's sort is unknown. Library authors can register their own
[types and methods](modules.md#choose-an-interpretation).

## One calling convention

Mathematical arguments come first, then evidence in declaration order.
A function returns one proof value. A block exports its result. Local
lemmas, branch assumptions and unpacked witnesses stay in scope only for
their continuations. Write an explicit `auto()` for a search hole. Equality
methods `.symm()`, `.trans(rhs)` and `.congr(arg)` expand to the corresponding
`Eq` primitive, with the receiver first. For other relations `.trans(rhs)`
uses the unique composition rule for the two relation heads in the profile.
The resulting application still needs the original permission. Use `calc!`
to show intermediate endpoints explicitly.
Ill-shaped methods fail during lowering. A wrong middle term, a forbidden
rule or a missing discharge fails independent review.

A named premise makes it possible to tell two proofs of the same
proposition apart. A caller can use a whole existential package, or
open it locally with `let (x, hx) = found;`. The continuation must work
for every such `x`. This gives a logical witness without choosing any
runtime value. Likewise `h: proof!(p || q)` can be returned unchanged.
Use `assert!(p, evidence);` for a mandatory check and `let h = evidence;`
to name a reusable fact. Both must pass review even when the final
expression ignores them.

## Induction and inversion

In [substitution and preservation](../examples/laws/src/transport.rs),
the outer `match term` selects the induction parameter. This works for
a match on a named parameter of a registered family with a direct recursive
call in an arm. A match without recursion remains an ordinary case split.
Write `#[decreases(term)]` to specify the parameter explicitly, including
when recursion is hidden inside a macro. The independent planner checks
that the decreasing argument is an immediate recursive field.

```rust
let (domain, hf, hx) = Typing::app_inv(ht);
let left = substitution(hf, hs);
let right = substitution(hx, hs);
let app = Typing::apply_term(left, right);
app.rewrite(Tm::sub_app())
```

Here `domain` is the existential witness. The remaining fields project its
conjunctive evidence. `(a, b, c)` follows `(a, (b, c))` exactly. Group a
left-nested conjunction explicitly. The same rule applies after the value
fields of a case such as `Beta(a, body, redex, shape)`. Each named fact gets
its own checked projection and remains subject to the permission policy.

## Restrict evidence

`#[using(...)]` narrows the available facts and rules. `#[by(name)]`
selects a solver for holes. The evidence file never supplies the authority
to install a rule. The verifier must select the expected statement and
library independently. For ordinary source the reviewed input is the
lowered book. For canonical generated functions `check-function` also
checks the text and any supplied lowering against the fixed specification.

## Rewrite a proof value

Give the result an expected proposition, either at a binding or as the
return type. The type of the receiver tells the elaborator where to start.

```rust
pub fn replace<A>(x: A, y: A, p: fn(A) -> Prop,
                  xy: proof!(x == y), hx: proof!(p(x))) -> proof!(p(y)) {
    hx.rewrite(xy)
}
```

`.rewrite` compares the two propositions. Unchanged subterms contribute
reflexivity. At each changed application it processes the function before
the argument. Give one equality per changed subtree in that order.
`lam.rewrite(shape, arrow)` in [preservation](../examples/laws/src/transport.rs)
changes both the term and its type. The elaborator can insert symmetry
independently at each site. Lean sees the actual `Eq::symm`, congruence and
transport steps. The method needs no domain-specific cast or solver.

## Calculate with named reasons

Write the endpoints of each edge and supply the reason after `by`.

```rust
calc! {
    eval(smartAdd(left, right), env) == eval(smartAdd(left, Const(0)), env)
        by literal;
    _ == eval(left, env) by Expr::drop_zero();
    _ == eval(left, env) + 0 by Int::add_zero();
    _ == eval(left, env) + eval(right, env) by vanished;
}
```

Here `_` repeats the last right endpoint. In the [complete proof](../examples/laws/src/smart_add.rs)
`literal` changes a subexpression and `Int::add_zero()` is used in reverse.
An equality row accepts comma-separated reasons, as in the
[recursive simplifier](../examples/laws/src/simplify_law.rs). A row over
another relation takes one proof of that edge.

Only the supplied reasons participate. Their order is fixed. The elaborator
uses the two endpoints to infer omitted mathematical arguments, positions and
directions. If several assignments work, bind the reason to a typed name or
supply its arguments. For example, `by Nat::add_comm()` can match a sum
in both directions. `by Nat::add_comm(m, n)` identifies one instance.
An unused or missing reason is an error.

Use `=>` to supply an exact proof expression, including `=> auto()` for
a search request. `Eq::lift(...)` keeps the direction of each argument.
These explicit forms can also disambiguate a row. Test the example with
`cargo alaya --manifest-path examples/laws/Cargo.toml --module addition --no-search`.

## Sharing a specification

The [profile](../Alaya/Language/Basis.lean) fixes the interpretation of
type constructors and constants as well as the library of permitted facts.
Its public name travels with the catalog. The name helps detect a stale
import. Checking the interpretation still requires a verifier-owned
environment and kernel checking of each native proof.

[Interface](../Alaya/Language/Linking/Interface.lean) carries definitions, laws
and available strategies. `BOOK.lower_with_definitions` returns the book
and the bodies used to elaborate it. Pass both to `Interface::from_book`
with the original profile, as in the [test exporter](../tests/integration/limits/solver/src/bin/limits-export.rs). A failed
import leaves the caller's catalog unchanged. The Lean verifier compares
the exported laws to the actual program and checks imported theorems,
including any the client never calls. [Permission checks](../Alaya/Language/Metatheory/Permissions.lean)
also apply to invocations without premises or solver requests.

All exports use the same kind of law. A law may specify the existence of a
result. Connecting such a law to an executable function, a return operand
or a resource transfer requires a separate implementation proof. A proof
file cannot declare its own execution authority.

## Reading a proof

In [chain](../examples/proofs/src/steps.rs) the ordinary arguments are
`a, b, c, d: Int` followed by the three bounds `ab`, `bc` and `cd`.
The first line derives `a <= c` and the second derives `a <= d`.

```rust
let ac = ab.trans(bc);
ac.trans(cd)
```

The [calculation](../tests/integration/language/calculations.rs) spells out the
endpoints and supplies the same three reasons. Both versions use
`Int.le_trans`. A missing middle endpoint, a denied rule and a false
assertion have [separate counterexamples](../tests/integration/language/controls.py).

We compared two calling conventions on this chain, an existential
passthrough and a disjunction, keeping rules and search budget fixed.

| Case | Calls that enrich an implicit context | Evidence values |
| --- | --- | --- |
| Chain | The endpoints identify a bound. Two proofs of the same bound require a further selection convention. | The two operand names select the exact proofs. |
| Existential with no concrete value | Returning a mathematical expression is insufficient. The body needs a way to forward the whole postcondition. | The existing package is a valid result. |
| Disjunction with no selected side | A case split or automatic selection would add work to the identity proof. | The input itself is a valid result. |
| Local block | Exporting a fact requires specifying what remains visible to callers. | Only the final expression escapes. |

We chose evidence values. This is a design judgment based on source review
and checked examples. There has been no reader study. The strategy API
remains available for writing producers. The proof language has a single
argument order and a single meaning of return, including inside branches.

For larger examples, follow the recursive result in
[reverse over append](../examples/proofs/src/structural.rs), the lifted premise
in [higher-order composition](../examples/proofs/src/nesting.rs) and the change
of environment in [substitution](../examples/proofs/src/induction.rs).
[Testing](testing.md) explains how to run them against independent goals.

## What is proved

For a representable, linked pure specification and an accepted derivation,
[function_complete](../Alaya/Language/Metatheory/Acceptance.lean) relates validation
to direct review and the remaining publication checks.
[relative_complete](../Alaya/Language/Surface/Function.lean) constructs
canonical Rust source, recovers the ordered permissions and quoted proof,
and reconciles a proposed lowering. This explicit subset includes
`by_contract!` for an entire derivation. Neither completeness of ordinary
statements alone nor correctness of arbitrary Rust execution follows.
The Lean reader covers canonical text. The wider syn grammar produces
untrusted input. The library has no dependency on SVR or Noel.

Use `lake build alaya-proof` and `cargo build --locked -p alaya` for the
[standalone example](../README.md#try-a-proof). The executable can also
emit obligations with `plan BOOK.json`. Feed them to `alaya-solve` and
run `check BOOK.json EVIDENCE.json` to replay in a fresh process.
`alaya-quote` translates named evidence between the wire format and Rust.
The solver and the verifier need no shared memory or process state.
