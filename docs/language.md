# Writing a checked proof module

Use the `alaya` crate with its `language` feature. An inline proof module
can share a file with other Rust items. Each module has its own scope.
Import `Alaya.Language` in Lean to use the independent reviewer.
The [sample book](../examples/proofs/src/values.rs) starts with
an equality proof.

```rust
#[alaya::module]
pub mod compare {
    pub fn trans<A>(a: A, b: A, c: A, ab: proof!(a == b), bc: proof!(b == c)) -> proof!(a == c) {
        ab.trans(bc)
    }
}
```

The macro captures the source in `compare::BOOK`. Call
`BOOK.lower(&profile, &imports)` to build the program. Supply a verifier-owned
profile, linked declarations and a fixed expected law to the reviewer.
The host can implement `Solver::propose`. A cache hit is another proposal.
The Lean planner still checks each obligation, including unused assertions.
The [mathematical front end](../crates/alaya-core/src/math.rs) also serves
`#[logic]` and `#[goal]`. All three forms share types, operators, name
resolution, binders and term elaboration. The [feature list](rust.md#what-the-attributes-generate)
explains how to use only descriptors or only the typed Rust API.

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
`cargo alaya -p proofs --example definitions --no-search`.

The list contains Rust paths. A formula uses each definition's logical
name, even if a Rust `use` renamed the path. A `#[goal]` only describes a
statement. To use a lemma, supply its proof or import a checked law.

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
runtime value. Likewise `h: proof!(Or(p, q))` can be returned unchanged.
Use `assert!(p, evidence);` for a mandatory check and `let h = evidence;`
to name a reusable fact. Both must pass review even when the final
expression ignores them.

`#[using(...)]` narrows the available facts and rules. `#[by(name)]`
selects a solver for holes. The evidence file never supplies the authority
to install a rule. The verifier must select the expected statement and
library independently. For ordinary source the reviewed input is the
lowered book. For canonical generated functions `check-function` also
checks the text and any supplied lowering against the fixed specification.

## Sharing a specification

The [profile](../Alaya/Language/Basis.lean) fixes the interpretation of
type constructors and constants as well as the library of permitted facts.
Its public name travels with the catalog. The name helps detect a stale
import. Checking the interpretation still requires a verifier-owned
environment and kernel checking of each native proof.

[Interface](../Alaya/Language/Interface.lean) carries definitions, laws
and available strategies. `BOOK.lower_with_definitions` returns the book
and the bodies used to elaborate it. Pass both to `Interface::from_book`
with the original profile, as in the [provider](../examples/limits/src/verification.rs). A failed
import leaves the caller's catalog unchanged. The Lean verifier compares
the exported laws to the actual program and checks imported theorems,
including any the client never calls. [Permission checks](../Alaya/Language/Permissions.lean)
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

The [calculation](../tests/language/calculations.rs) spells out the
endpoints and supplies the same three reasons. Both versions use
`Int.le_trans`. A missing middle endpoint, a denied rule and a false
assertion have [separate counterexamples](../scripts/controls.py).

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
[function_complete](../Alaya/Language/Acceptance.lean) relates validation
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
