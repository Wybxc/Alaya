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
Every scope, proof argument and conclusion in d must refer to an existing
entry. This structural premise is explicit as `InBounds`. Acyclicity,
scope discipline, typing and logical acceptance remain the responsibility
of the original checker.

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

This is a theorem about the abstract syntax of evidence at a **single
obligation**. It gives no decision procedure, no promise of terminating
search and no completeness theorem for the program planner. It does not
prove that a Rust parser, pretty printer, file codec or toolchain implements
the abstract syntax for all inputs. The source and machine limits remain
separate from the mathematical result.

## Executable checks

Run `lake build svr-proof`, `cargo build --locked -p svr-proof` and
`lake env python3 scripts/expressions.py`.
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
lake env "$proof" check "$book/program.json" out/closed.json
```
