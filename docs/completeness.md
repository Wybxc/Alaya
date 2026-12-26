# From a derivation to a pure proof program

Fix the interpretation before giving the checker a proof. In the public
[example](../crates/examples/src/witness.rs) the only value in scope is a
predicate. There is no variable of type `A`, closed term of type `A`, or rule
for choosing a witness.

```rust
#[theorem]
#[using(h)]
#[requires(h, Exists(|a: A| r(a)))]
#[ensures(r(result))]
pub fn unpack<A>(r: fn(A) -> Prop) -> A {
    return_proof!(h);
}
```

The result is logical. The goal at this line is the existential itself.
The only step in the resulting Alaya proof is `hyp 0`. A client may use
the result as a fresh logical variable.

```rust
#[theorem]
#[requires(found, Exists(|a: A| r(a)))]
#[requires(step, Forall(|a: A| Imp(r(a), s(a))))]
#[ensures(s(result))]
pub fn map<A>(r: fn(A) -> Prop, s: fn(A) -> Prop) -> A {
    #[using(found)]
    #[proof(found)]
    let (a, ha) = unpack(r);
    #[using(ha, step)]
    #[proof(step(a, ha))]
    return a;
}
```

Here `a` names the logical value and `ha` is evidence of `r(a)`.
Each namespace has its own scope. The client discharges
the precondition of `unpack`, then proves the continuation under an
**arbitrary** `a` and its postcondition. The final `return a` uses ordinary
existential introduction. The same machinery works for nested calls.

## Three levels of completeness

1. [LogicalReturn.lean](https://github.com/Wybxc/Alaya/blob/edbb3cb15f62fef4e165b92a61caf6f144054ca4/Alaya/Program/LogicalReturn.lean) proves semantic
   completeness of a finite block for any valid pure relation. In Alaya's
   block semantics, `conclude Q` chooses under `Q` and immediately returns
   that bound value. Its WP at `K` is `(∃ r, Q r) ∧ ∀ r, Q r → K r`.
   At `K = Q` this is equivalent to `∃ r, Q r`. All admissible results are
   possible outcomes. An empty relation fails. No selection operator or
   uniqueness assumption occurs in this proof. Theorems `checks_iff` and
   `conclude_post` have empty axiom sets.
2. [Completeness.lean](../Svr/Proof/Completeness.lean) proves relative
   completeness of actual Proof IR. For every well-formed specification
   `C` under input `i`, site `s`, and Alaya derivation `d` compiled for
   `C.claim i`, there exist a program `p` and a hole-free expression `e`
   satisfying `Specification.Realizes C i d s p e`. No program, list of
   answers or successful planning run is given. `construct` exhibits both
   objects. `unit_complete` specializes the conclusion to the ordinary
   postcondition, and `returning_complete` keeps the original return type
   and existential binder.
3. [WitnessBook.lean](../WitnessBook.lean) installs five actual Rust
   programs as native Lean theorems. The real Rust front end and kernel
   replay are exercised separately from the Lean construction theorem.
   Their transitive axiom audits allow only `propext`, `Classical.choice`
   and `Quot.sound`. This includes the logical foundations of the backend.

## What is fixed

A specification is a public law plus the exact allowed rule IDs. Its law
contains an ID, a number of prenex type parameters, a list of typed
arguments, named preconditions, an optional logical return type and a
postcondition. Its statement binds arguments by universals, premises by
implications and a result by an existential. `Unit` has no existential.
Alaya checks it as a proposition under the verifier's ambient context Γ.
The signature, interpretation, local definitions, previous imports and Γ
all come from `Input`. The declaration must have a fresh, non-reserved ID,
no registered alias of its closed goal, compatible linked imports,
authorized permissions and a valid typed registry. A structural recursion
annotation describes one implementation and is absent on a pure
declaration.

Open Γ is supported for a single judgment. A module closes its section by
using a law's arguments and preconditions. Export with a nonempty ambient
context is rejected. The theorem is for finite, representable Alaya syntax.
It makes no completeness claim for BI resources, a runtime Rust function,
total recursive definitions, or an arbitrary mathematical proposition
outside the registered logic.

## How the construction works

The proof of a whole contract can introduce the telescope in the proof
expression itself. This is the identity case of obligation composition.

```rust
#[theorem]
#[using()]
#[requires(eq, x == y)]
#[ensures(y == x)]
pub fn symmetry<A>(x: A, y: A) {
    by_contract!(forall(|a: A| forall(|b: A| imply(a == b, |h| Eq::symm(h)))));
}
```

The constructor uses `by_contract!` with `quoteProof d`. It does not
split an arbitrary existential derivation in search of a concrete witness.
The planner checks the declaration and emits one mandatory root, preserving
the context, permissions and target. It uses no private lemma and no
assembly certificate. The same optimization applies if a single open job
closes syntactically to the entire statement. Other proof programs retain
the usual cut, eliminator and call rules. A whole-contract proof in a
continuation is rejected. A branch-local `return_proof!` must prove the
current existential and cannot erase earlier requirements.

* `plans`, `obligation` and `align` prove success of the actual planner,
  independent intent schedule and alignment pass. They depend only on
  declaration well-formedness.
* `no_search` proves deterministic reconstruction of the only answer.
  `same_action` reduces the module verifier's `review i p none out` to
  putting the original proof through `installRoot` and certifying the
  source schedule. No theorem of the target is in the input rule table.
* `Realizes.logical` proves equivalence of the full `Accounted` proposition
  and Alaya's `Claim.holds` on the original judgment. `Realizes.validator`
  preserves the exact independent validator action. Successful compilation
  is an intermediate result of Alaya's candidate builder and is sufficient
  for this construction. **Validation is still required.** An invalid
  kernel proof stays invalid.
* The Lean equality of MetaM actions does not model execution of Lean's
  kernel, name allocation, loading an incompatible environment or running
  out of resources. The checker needs the chosen library and rule
  implementations installed under their declared names, a fresh target
  namespace, and sufficient resources. Construction gives no extra
  permissions if those conditions fail.

## Replay

```sh
lake build WitnessBook Svr.Proof.Completeness svr-proof
cargo build --locked -p svr-proof -p svr-examples
lake env python3 scripts/witness.py
```

The runner compares the two Rust staging paths to the fixed program,
removes the producer from the search path and runs a new checker in a
directory containing only the program. The negative controls include
escaping assumptions, witness capture, selecting a favorite value,
equating two independent results, changing the postcondition to another
true proposition, unchecked assertions and unfilled holes.

## Producing an entire Rust theorem from a derivation

The [standalone experiment](../scripts/programs.py) starts with ordinary
Alaya derivations and declarations defined independently. There is no
input proof program or obligations file. It uses a Unit judgment, a
two-type-parameter theorem with a higher-order relation and two premises,
the abstract witness, and a concrete witness using only
`Int.lt_add_one`. For each one it checks the original Alaya proof,
prints a full Rust module, runs `rustc` and the real source elaborator,
and verifies both routes in separate processes with search disabled.
It requires equality of the entire claim and of every step of the final
proof. The temporary verification directories contain no original
certificate or other answers.

```sh
lake env python3 scripts/programs.py
p=.lake/build/bin/svr-proof
d=out/programs
lake env "$p" check-derivation "$d/unpack.spec.json" "$d/unpack.certificate.json"
"$p" write-theorem "$d/unpack.spec.json" "$d/unpack.certificate.json" > "$d/unpack.rs"
target/debug/svr-elab "$d/profile.json" "$d/unpack.rs" > "$d/unpack.program.json"
lake env "$p" check-theorem "$d/unpack.spec.json" "$d/unpack.rs" "$d/unpack.program.json"
```

The optional final argument is the proposed Rust lowering.
[Theorem.lean](../Svr/Proof/Surface/Theorem.lean) proves that the
canonical file reads back to the constructed program, that matching a
lowering preserves the actual checker action, and that every accepted
file reprints exactly. The fixed header is compared against an
independently supplied declaration and permission list, including both
binder names and the return type. The verifier also compares the parsed
Rust program's declaration, two source locations, exports and proof
expression. It cannot accept a different proposition by changing the
program and evidence together.

The text proof is about this canonical reader. It is not a proof of
`syn`, `rustc`, JSON deserialization, the physical file system, or the
faithfulness of the wider author grammar. The extra Rust interoperability
experiment covers flat named modules, closed ambient sections, supported
identifiers, indices that fit on the host, and the tested logical
signatures. Open Γ is a parameter of the Lean results. It is supplied by
the verification context rather than exported by the Rust module.

## Explicit signatures from the same derivations

The low-level writer can produce a Rust function with values followed
by explicit proof arguments, and a `proof!` or `exists!` result. Its
`by_contract!` body introduces the full telescope itself. This is the
reflection entry for arbitrary derivations, including shared steps
whose source order matters. For ordinary hand-written proofs start
with [map](../corpus/map/README.md) and [unpack](../corpus/unpack/README.md).

```sh
lake env python3 scripts/programs.py
p=.lake/build/bin/svr-proof
d=out/programs
f="$d/map_function"
"$p" write-function "$f.spec.json" "$f.certificate.json" > "$f.rs"
target/debug/svr-elab "$d/profile.json" "$f.rs" > "$f.program.json"
lake env "$p" check-function "$f.spec.json" "$f.rs"
lake env "$p" check-function "$f.spec.json" "$f.rs" "$f.program.json"
```

The [field readers](../Svr/Proof/Surface/Function/Fields.lean) consume
the actual lists of values, permission strings, proof parameters and
type parameters. [Header reconstruction](../Svr/Proof/Surface/Function/Header.lean)
reads their types and propositions with scoped names, including the
return binder. The decoded proof signature is lowered through
`ProofSignature.spec`. The required input for this decoding is just
the token stream. `lower_header` proves that the emitted header recovers
the entire specification including the order of its permissions.

[FunctionSource](../Svr/Proof/Surface/Function.lean) composes that
result with the existing 21-rule evidence reader. `read_source` gets
back both the specification and the quoted derivation. `parseAs` checks
the independently supplied specification and requires exact canonical
reprinting. `faithful` proves the converse for accepted text. Both
surface conventions share the comparison against a proposed Rust
lowering, including its sites, exports, code and hints. `same_review`
equates review on the accepted lowering to review from the file alone.
The comparison accepts exactly one public declaration in this mode.

`FunctionSource.relative_complete` assumes a representable explicit
signature, a well-formed specification over the fixed input and a
compiled derivation. It produces the file, the reconstructed program,
a hole-free proof and the same planner and verifier action through
`Realizes`. `Acceptance.function_complete` replaces the well-formedness
and compilation premises by independent link checking and a successful
Alaya validation run as described below. Neither theorem takes an
already planned program, an answers file or a choice operation as input.

The canonical writer uses distinct Rust identifiers in a flat public
module, no anonymous hypotheses and no decreases annotation. Value
names matching the reserved lambda index pattern `vN` are excluded.
Numeric-looking identifiers such as `x0` are parenthesized in formula
positions to keep them distinct from internal indices. The canonical
header spells each incoming proposition as a proof, even when the
corresponding convenient spelling is a proof function or an existential
package. Logical package results retain their actual relation and type.
The wider author grammar and rustfmt output do not need to be canonical
to use the ordinary Rust frontend.

The six explicit-function experiments include the four original
judgments, a 13-step existential map with a quantified premise, and
a test of numeric names and two authorized unused rules. They compare
the original claim and each proof step, first from source and then
with actual Rust lowering, in fresh processes without search. Changes
to the result, a hypothesis, a scope edge, permission order or the
proposed lowering are tested separately. These tests cover the named
inputs to `rustc` and `syn`. A general correctness proof for those
programs is outside the text theorem.

## Starting from a successful validator execution

[Acceptance.lean](../Svr/Proof/Acceptance.lean) removes the separate
`Compiled` premise. `Runs` is an equation on the actual Lean `MetaM`
action at given meta and core contexts, state references and input and
output world tokens. The optional upstream
[validation interface](https://github.com/Wybxc/Alaya/blob/30d1332ba31c85e3bc61c2553fbce84195babdca/Alaya/Proof/Acceptance.lean)
provides `validated_checked` for compilation, authorization and typing
and `validated_iff` for the full transition through the kernel.
[Quotation and permissions](https://github.com/Wybxc/Alaya/blob/30d1332ba31c85e3bc61c2553fbce84195babdca/Alaya/Evidence/Acceptance.lean)
give exact reconstruction and the provenance of every direct fact.
The downstream `permittedFacts` theorem instantiates the latter on the
independently fixed specification. No SVR theorem unfolds the candidate
builder. The analysis leaves opaque IO primitives and the kernel intact.

`Acceptance.complete` assumes a fresh, compatible, alias-free input
declaration, absence of an implementation-specific decreases annotation,
and a successful validator action on that claim and derivation. It derives
the program, all the fields of `Realizes` and the actual replay action.
`text_complete` additionally requires representable Rust header names.
The declaration name passed to validation is the same in both runs.
Starting with the original input world, executing the replay action has
exactly the effect of publishing the validated declaration in the returned
world. The remaining work includes kernel and axiom checks for the
exported theorem, coverage and source accounting. Those operations do
not run any solver. A name collision or exhausted process budget can
still prevent publication. This theorem does not establish the correctness
of the Lean kernel or model its compiled runtime.
