# Evidence without a search assumption

The program determines **which** obligations must be proved. Its contracts,
case analysis, scopes, assertions and continuations determine the judgment
at each leaf. An expression describes **how** to prove one such judgment.
A hole is a request for evidence at a particular place in the expression.
A finished derivation is consumed by Alaya in a separate process.

## Audit of the pinned backend

[Derivation](https://github.com/Wybxc/Alaya/blob/6c468c61cc2d0c6c1a52ce9357e0786f6155eeb3/Alaya/Proof/Derivation.lean)
has 21 inferences. [Rules](https://github.com/Wybxc/Alaya/blob/6c468c61cc2d0c6c1a52ce9357e0786f6155eeb3/Alaya/Proof/Kernel/Rules.lean)
enforces the scope edge of each use. The older surface let an author name
a local fact, restrict permissions or choose a strategy. None of those
choices could specify an arbitrary intermediate inference. In particular
an authorized rule need never occur in a solver's result.

| Backend operations | Expressible evidence |
| --- | --- |
| fact, hyp, specialize | Registered rule with type arguments, assumption, value instantiation |
| weaken, intro, funext | Parent use, discharge of an assumption or variable, extensionality |
| apply, pair, first, second | Modus ponens, conjunction and projections |
| witness, casesExists | Introduction with a witness, elimination to an external result |
| refl, symm, trans, congr | Reflexivity, symmetry, composition and application congruence |
| rewrite, transport | Direction and occurrence in an application, transport of a proposition |
| convert, beta, unfold | Checked conversion or normalization with fuel, explicit definition expansion |

An arbitrary typed variable and an assumed proposition are the two binder
forms. The root scope and original assumptions come from the verifier.
Weakening crosses exactly one edge toward a child. Introduction and
extensionality discharge a direct child. Elimination of an existential
demands the universally quantified implication at the outer scope.

## Relative completeness of one obligation

Fix the signature, interpretation, context Γ, proposition P, declarations
and direct dependencies. Suppose an Alaya derivation d establishes Γ ⊢ P.
An accepted derivation must pass `Alaya.Proof.compile` before the kernel
sees it. [Bounds](../Svr/Proof/Bounds.lean) proves `compile_ordered`
directly from that function, including the cases of `AtStep.infer` and
both loops that build scopes and steps. Every argument and parent must
precede its use. Every reference, including the designated conclusion,
must be in bounds. These are consequences of successful compilation.

[Expression](../Svr/Proof/Expression.lean) defines a let-normal form of
evidence with distinct names for contexts and subproofs. Arguments refer
to names. A shared subproof is bound once. Types and terms use the same
Alaya syntax as the contracts. There is no constructor for inserting a
certificate. The elaborator resolves names, checks arities and selects
backend operations. It does not accept a solver argument.

[Quotation](../Svr/Proof/Quotation.lean) proves the following statements.

* `holeFree` excludes any hole from `quoteProof d`.
* `quote_exact` proves `elaborate (quoteProof d) = .ok d` under the
  reference bounds. The proof covers every operation, binder and shared
  reference, including unused checked steps.
* `relative_complete` transports any fixed acceptance predicate along
  that equality. `same_validator` specializes to the actual Alaya
  validation action with identical environment, claim and output name.
* `compiled_complete` combines the results. Its only premise is successful
  compilation by the original Alaya compiler. It gives hole freedom, exact
  re-elaboration and equality of validation actions. Compilation alone
  grants no theorem. If validation accepts the original, the identical
  action accepts the reconstruction.

This is a theorem about the abstract syntax of evidence at a **single
obligation**. [Answers](../Svr/Proof/Answers.lean) lifts this result over
a list of answers to the requests of a *fixed program*. The proofs
`paths`, `explicit` and `quote_close` show that paths and order are
preserved and elaboration of the hole-free list returns the original
answers. `same_checker` proves equality of the whole `checkBook` action,
which regenerates the program and rechecks its dependencies. It gives no decision procedure, no promise of terminating
search and no completeness theorem for the program planner. It does not
prove that a Rust parser, pretty printer, file codec or toolchain implements
the abstract syntax for all inputs. The source and machine limits remain
separate from the mathematical result.

## Refining a proof in place

Start with the same assumptions and conclusion in each case.

```rust
#[theorem]
#[requires(ab, a == b)]
#[requires(bc, b == c)]
#[using(ab, bc)]
#[ensures(a == c)]
pub fn chain(a: Nat, b: Nat, c: Nat) {
    exact!(Eq::trans(ab, _));
}
```

An empty body asks for the entire postcondition. The version above asks
only for `b == c`. Writing `exact!(Eq::trans(ab, bc));` closes the last
hole. The three versions have the same claim, assumptions, signature and
permissions. The second has a smaller request for search. In the third,
`svr-solve --no-search` merely returns the already determined steps. It
fails on the first two versions with the path of an open obligation.

For a fully explicit program the shortest path skips the answer file entirely.

```sh
lake build EvidenceBook svr-proof
lake env .lake/build/bin/svr-proof check --no-search proofs/authored/program.json
```

[EvidenceBook](../EvidenceBook.lean) fixes 13 native theorem types for
the 21 obligations in this program. The replay test regenerates the IR
both through the Rust host and from the source file. It checks equality
with the kernel build input. A deliberately incomplete assumption-only
strategy fails on the empty body of `chain`. The explicit body succeeds
even with that same strategy selected.

The [authored examples](../crates/examples/src/evidence.rs) use the same
expression language throughout.

| Location | Supply evidence |
| --- | --- |
| Assertion or named local fact | `assert!(p, proof)`, `have!(h, p, proof)` |
| Final Unit goal | `exact!(proof)` or `show!(p, proof)` |
| Premises of a contract or case principle | `#[proof(p1, p2)]` in premise order |
| Witness postcondition | `#[proof(proof)] return value;` |
| Individual relation inside `calc!` | `#[proof(proof)] a == b;` |

`forall(|x: Nat| ...)`, `imply(p, |h| ...)` and `funext(|x: A| ...)`
open child contexts and discharge them. A proof block can bind a shared
subproof with `let`. Use `weaken` for each edge crossed by an already
constructed subproof. A local assumption is resolved where it occurs.
`rule` and `instantiate` use the same direct permissions as the declarative
version. `#[by(...)]` chooses a strategy only for unresolved holes.

Lean [prepares](../Svr/Proof/Refine.lean) the expression using the lexical
substitution and filtered assumptions of the original obligation. It
[infers](../Svr/Proof/Holes.lean) expected propositions for common holes.
If the middle of `Eq::trans(_, _)` is unknown, write `hole(a == b)` or
a complete subproof. Failure to infer does not request a proof of the
parent. A hole under a binder carries the extended context. Search cannot
supply the context or grant itself a rule.

During independent replay each answer to a hole is checked at that exact
judgment. The checker renames and [inserts](../Svr/Proof/Splice.lean) its
quotation, then checks the entire assembled derivation under the original
claim. `Refine.retained` proves that the explicit bindings, including their
arguments, persist in order, the original binders remain a prefix, and the
result name stays fixed. A complete expression is elaborated again and a
different submitted proof is rejected even if it proves the same thing.
The kernel-checked schedule includes the authored expression and its
lexical substitution. The schedule theorem establishes the propositions
at those sites. Checking the identity of the submitted steps is a separate
operation in the replay driver.

## Executable checks

Run `bash scripts/proofs.sh`. The [roundtrip test](../scripts/expressions.py)
reconstructs saved derivations, including the higher-order and STLC books.
The [refinement test](../scripts/authored.py) checks the three versions of
`chain`, explicit proofs at every kind of obligation, holes under binders,
invalid supplied proofs, escaped assumptions and forbidden dependencies.
The suite also replays the library with `svr-link exports`, including a
use of a transparent definition. It computes the set of inferences and
binder forms in all the reconstructed proofs and fails if coverage drops
below the 21 inferences or the two forms of binding.
The `quote` and `elaborate` commands expose the two deterministic passes.
Between those passes `svr-quote print` emits ordinary Rust modules with
named lets. `rustc` compiles them through the staging macro. Then
`svr-quote parse` resolves the expressions again using the original
obligations. Comments display the local context solely for the reader.
Open-signature symbols that cannot be spelled as a Rust path may be
escaped individually. The parser still checks their types. The test checks
equality of both expression trees and of the saved and reconstructed
derivations before fresh independent replay. Missing names, repeated bindings, wrong arities
and unfilled holes must fail deterministic elaboration.

The following example leaves a readable module in `out/quote.rs`.

```sh
mkdir -p out
proof=.lake/build/bin/svr-proof
quote=target/debug/svr-quote
book=proofs/fundamentals
"$proof" plan "$book/program.json" >out/jobs.json
"$proof" quote "$book/evidence.json" >out/named.json
"$quote" print out/jobs.json out/named.json >out/quote.rs
"$quote" parse out/jobs.json out/quote.rs >out/read.json
"$proof" elaborate out/read.json >out/closed.json
lake env "$proof" check-expressions "$book/program.json" out/read.json
lake env "$proof" check "$book/program.json" out/closed.json
```
