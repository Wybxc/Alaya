# Evidence without a search assumption

The program determines **which** obligations must be proved. Its contracts,
case analysis, scopes, assertions and continuations determine the judgment
at each leaf. An expression describes **how** to prove one such judgment.
A hole is a request for evidence at a particular place in the expression.
A finished derivation is consumed by Alaya in a separate process.

## Audit of the pinned backend

[Derivation](https://github.com/Wybxc/Alaya/blob/4c7a698ca50be34022b8f1fc9caa821450517aad/Alaya/Proof/Derivation.lean)
has 21 inferences. [Rules](https://github.com/Wybxc/Alaya/blob/4c7a698ca50be34022b8f1fc9caa821450517aad/Alaya/Proof/Kernel/Rules.lean)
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
sees it. [Bounds](https://github.com/Wybxc/Alaya/blob/4c7a698ca50be34022b8f1fc9caa821450517aad/Alaya/Evidence/Bounds.lean) proves `compile_ordered`
directly from that function, including the cases of `AtStep.infer` and
both loops that build scopes and steps. Every argument and parent must
precede its use. Every reference, including the designated conclusion,
must be in bounds. These are consequences of successful compilation.

[Expression](https://github.com/Wybxc/Alaya/blob/4c7a698ca50be34022b8f1fc9caa821450517aad/Alaya/Evidence/Expression.lean) defines a let-normal form of
evidence with distinct names for contexts and subproofs. Arguments refer
to names. A shared subproof is bound once. Types and terms use the same
Alaya syntax as the contracts. There is no constructor for inserting a
certificate. The elaborator resolves names, checks arities and selects
backend operations. It does not accept a solver argument.

[Quotation](https://github.com/Wybxc/Alaya/blob/4c7a698ca50be34022b8f1fc9caa821450517aad/Alaya/Evidence/Quotation.lean) proves the following statements.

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

## Which author evidence reached validation?

[Review.reviewed](../Svr/Proof/Review.lean) starts with the public
`review i program none out` returning a plan and an action, and a successful
run of that action. It recovers the plan and the successful alignment
against the author's program. For **every** original job, including
unreferenced assertions, it recovers a fixed derivation from `Refine.work`
and a successful `Alaya.Proof.validate` on that very derivation and
job claim in `i.basis.env`. No external answer list is assumed.
`CheckedJob.validate` specializes the result to an independently
identified derivation.

The proof follows both the single-root case and the assembly loop.
`explicit_answers` relates two traversals to the original list of jobs.
`matching` proves the path check preserves that exact order and rejects
a repeated path. In the assembly loop the answer list and index range
last through the final job. Only the assembly can see the leaf lemmas.
The formal hypothesis uses the state transition of the Lean action.
It does not assert that a particular executable ran or that the Rust
front end submitted every expression written in a source file.

### When only some reasons are supplied by the author

[Review.mixed_source](../Svr/Proof/Mixed.lean) starts from the same
two success hypotheses with `some submitted`. It traces all source
requirements through alignment, the actual materialization loop,
matching by path and independent validation of the original claims.
It uses the per-declaration slice computed in `review`. No property of
the solver is assumed. There are three cases.

* A fixed reason uses the author's derivation. `fixed_requirement`
  works with either answer mode, including when other rows have holes.
* For a whole search obligation the validated derivation came from
  the submitted answer at its path.
* For a partial expression, `MixedJob.refined` gives the exact
  `elaborate (splice e parts)` result and a successful validation of
  that result on the parent claim. The prepared explicit instructions
  remain a sublist, the result name is unchanged and the original
  binders form a prefix. Each fragment is the named insertion of
  `quoteProof` of a separately validated answer.

[Refine.planned](../Svr/Proof/Requests.lean) ties the ordered requests
to the filtered hole bindings of the actual `prepare` result. It fixes
the view, preserves a specified proposition and uses the intersection
with the search palette. `MixedJob.gap_verified` recovers the validation
of each proposal and authorization of all its direct facts in both the
request and its enclosing job. This includes instructions after the
selected conclusion. The result is conditional on the checker action,
even when a concrete book is also installed by the build. The proof
starts from the lowered program. It does not formalize Rust parsing,
the host process or solver completeness.

## From a derivation to source text

[Surface.relative_complete](../Svr/Proof/Surface/Module.lean) lifts this
result to **concrete text**. Its hypothesis is a successful call to the
pinned `Alaya.Proof.compile` for a fixed resolver, translation, claim
and allowed rule table. It constructs a string and a hole-free expression.
Reading the string yields the expression under the original claim name.
Elaborating that expression returns the same derivation. For every
environment and output name, the validator action at the original claim
is unchanged. This last equality concerns the independent checker, not a
success flag from Rust.

The canonical syntax is a subset of the staged proof language. For
example, an explicit use of transitivity has this spelling.

```rust
#[svr_proof::module]
pub mod quoted{
    proof!( "evidence::chain/post" , {
        let p0 = premise( 1 ) ;
        let p1 = premise( 0 ) ;
        let p2 = Eq::trans( p0 , p1 ) ;
        p2 });
    }
```

* [Lex](../Svr/Proof/Surface/Lex.lean) proves a character-level inverse
  for the formatter, including escaped string literals and numeric names.
* [Types](../Svr/Proof/Surface/Types.lean) and
  [Terms](../Svr/Proof/Surface/Terms.lean) cover the full Alaya type and
  term syntax. Names `xN` denote values of the original claim, `sN` denote
  variables introduced in evidence and `vN` denote local lambda binders.
  The source spells out symbol identities and type arguments, with
  `symbol!` and `type_symbol!` for individual open-signature symbols.
* [Operation](../Svr/Proof/Surface/Operation.lean) proves the inverse for
  all 21 inferences. [Body](../Svr/Proof/Surface/Body.lean) reconstructs the
  binder table, named lets, shared references and final name. The reader
  has no access to a saved certificate or expected proof.
* `Surface.canonical` also checks the reverse direction on accepted files.
  Exact spelling prevents a name like `p01` from becoming `p1` unnoticed.
  For free formatting and named facts use the ordinary Rust author syntax.

[Answers](../Svr/Proof/Answers.lean) lifts the result from a **single
obligation** over all answers to requests of a **fixed program**. Paths
and order are preserved, including holes of a partial proof. Under the
same compilation condition per answer, `Surface.same_checker` proves
that replay from the printed text yields the original `checkBook`
action. This action regenerates the obligations and rechecks the
dependencies, assembly and kernel declarations.

[Pure program completeness](completeness.md) goes further by constructing
the program and proving planning succeeds from a derivation of the fixed
public contract. No theorem gives a decision procedure. The verified
reader here covers the canonical spelling.
The correspondence to Rust's lexer, `syn`, the author-facing pretty
printer, file codecs and the compiler remains an interoperability test.
The theorem uses mathematical naturals and strings. Real frontends also
have limits on memory, stack, identifiers, indices and fuel.

### Reading a file in order

In the [reversal proof](../corpus/recursion/at_use.rs),
`append_assoc` is public. The next function `reverse_append` is private
and uses associativity. The public `reverse_reverse` uses that private
function. Splitting the proof into lemmas changes both what the author
can call and what an importing client can see.

* [Review.sequence](../Svr/Proof/SequenceReview.lean) follows the actual
  successful `verifyBook` loop with or without supplied answers.
  `Sequence.focus` isolates any declaration between its prefix and suffix.
  The input at that point extends the original specification and rule
  tables by exactly the preceding checked declarations, in order.
  `export_laws` identifies the exported specifications in program order.
* `all_source` derives planning and coverage at any such declaration.
  `fixed_in_book` locates a requirement by its program and source index.
  A fixed certificate at that position underwent actual Alaya validation
  for that claim, including when the enclosing file contains holes.
* [Review.review_rule](../Svr/Proof/Publication.lean) identifies the
  actual rule returned to the next declaration with the closed root
  claim, parameter count, ID and selected native name. Leaf rules of a
  generated assembly stay out of this extension. The separate
  `Accounted` theorem installed by the kernel connects the root claim
  to the authored statement.

As with `Review.reviewed`, the premise is success of a specific
`MetaM` action. It includes the initial verifier environment. These
proofs neither provide ambient imports nor postulate successful
publication. The prefix relation records the individual successful
actions. It makes no claim about rolling back changes to external files.

### One explicit program

For a single fully explicit declaration we can remove the premise about
having a list of compiled answers. The [closed printer](../Svr/Proof/Surface/Closed.lean)
decodes the program, reruns planning and source alignment and asks for
every fixed answer, in order. It can print a syntactically complete
but invalid proof. Only the verifier installs declarations.

* [`Review.first`](../Svr/Proof/Book.lean) follows the successful
  `verifyBook` action through the first iteration of the module loop.
  It obtains the real `review` action in the initial environment.
* [`Surface.write_closed`](../Svr/Proof/Surface/ClosedReview.lean)
  starts from a single-program decode and a successful run of
  `explicitBook`. Each actual `validate` supplies the compilation needed
  by `recover_source`. The result identifies the output of
  `closed-source`, all recovered certificates and the `checkBook`
  action selected by `closedReplay` at an arbitrary destination name.
* `Surface.checked_closed` goes the other way. From successful
  `checkClosed` on the two input strings it derives the single-program
  decode, the plan, the exact source and recovered answers, and
  `Review.Covers` with a successful validation for every source
  requirement. The proof uses the explicit assignment of each job and
  the validation run during ordinary submitted-answer replay. It
  requires no injectivity hypothesis for JSON or the printer.

Here success means the [`Runs` equation](../Svr/Proof/Review.lean) about
a specific Lean meta action. These are conditional theorems. They do not
predict a successful second kernel invocation in an arbitrary state or
prove that the user's Rust file produced the intended program IR.
The [M2 example](replay.md#shared-proof) tests both of those transitions
in fresh processes. Partial expressions retain the ordinary
`source` and `check-source` path.

### A whole explicit file

The ordinary Rust file remains the place to read the proof. For
example, in [an induction step](../corpus/recursion/at_use.rs) the
line

```rust
_ == append(one, tail) => Eq::lift(single, reverse_reverse(tail));
```

shows both the calculation on the singleton and the hypothesis on the
smaller list. The caller got the preceding equality from a private
helper. To preserve the exact reasoning at every declaration, derive a
second, canonical Rust file for replay.

```sh
proof=.lake/build/bin/svr-proof
mkdir -p out
"$proof" catalog >out/catalog.json
target/debug/svr-elab out/catalog.json corpus/recursion/at_use.rs >out/reversal.json
"$proof" closed-source --module out/reversal.json >out/reversal.proof.rs
lake env "$proof" check-closed --module out/reversal.json out/reversal.proof.rs
```

[The module printer](../Svr/Proof/Surface/ModuleClosed.lean) runs the
planner, aligns every program and emits only fixed assignments. It
predicts the earlier root rules from the plans and chosen destination
name, without publishing them. The real verifier has to install each
root before proceeding. `singleton_answers` and `singleton_replay`
identify the existing one-declaration interface exactly on its domain.
Leaving out `--module` keeps the stricter arity check, including for M2.

[The module theorems](../Svr/Proof/Surface/ModuleReview.lean) use a
fixed verifier input and destination name.

* `write_module` starts from successful no-search verification of
  arbitrary program IR text. It derives the decode, every plan,
  the evidence file and the exact `checkBook` action selected by
  the reader. It requires no list of answers.
* `checked_module` starts from successful checking of two arbitrary
  strings. It recovers those same properties and a successful check
  of the recovered certificates. `FileProof.focus` identifies the
  earlier declarations, this program's fixed evidence segment and all
  its source obligations before continuing to the remaining programs.
* This is a result about actual actions in Lean. It does not predict a
  second execution in a different kernel state. Canonical evidence
  alone does not identify the original proof program. The verifier
  supplies the program independently. Rust macro expansion and
  `syn` lowering are tested separately.

[The process tests](../scripts/closed_module.py) compare the two
readers and every assigned certificate. The reversal file checks
9, 11 and 12 jobs in 8,016 canonical bytes. The five-function
[example](../crates/examples/src/functions.rs) checks 12 in 2,157
bytes, including a witness-free use of an existing existential. It
requires `--without Eq.trans` to exclude a direct alias. Adding
`--without Int.next_le_of_lt` makes the same program and evidence fail
at the lower-bound step. The [exclusion laws](../Svr/Proof/Exclusions.lean)
preserve exactly the remaining rules and default search bounds.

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

The following example leaves both spellings in `out/`. The canonical
reader and checker can run without a Rust executable after printing.

```sh
mkdir -p out
proof=.lake/build/bin/svr-proof
quote=target/debug/svr-quote
book=proofs/fundamentals
"$proof" source "$book/evidence.json" >out/canonical.rs
"$proof" read-source out/canonical.rs >out/parsed.json
lake env "$proof" check-source "$book/program.json" out/canonical.rs
"$proof" plan "$book/program.json" >out/jobs.json
"$proof" quote "$book/evidence.json" >out/named.json
"$quote" print out/jobs.json out/named.json >out/quote.rs
"$quote" parse out/jobs.json out/quote.rs >out/read.json
"$proof" elaborate out/read.json >out/closed.json
lake env "$proof" check-expressions "$book/program.json" out/read.json
lake env "$proof" check "$book/program.json" out/closed.json
```
