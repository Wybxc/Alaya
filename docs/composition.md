# Composing proof blocks and expressions

## Judgments

Fix a linked, interpreted Alaya signature Σ. Use Γ for typed mathematical
variables, Δ for pure hypotheses, D for the allowed external rule identities
and K for the continuation of a proof program. Each new binder has a
lexical scope. Mathematical variables and evidence have distinct namespaces.

| Judgment | Meaning |
| --- | --- |
| Γ ⊢ t : A | A well-typed term of the open, prenex logic |
| Γ ; Δ ⊢ᴰ e : P | Evidence elaborating to a checked derivation of P with the given permissions |
| Γ ; Δ ⊢ᴰ c ⇐ K | A program establishing wp c K, including every mandatory subproof |

Denotation uses the original fixed library, definitions and term.
Permissions are a check on derivations. Solver hints select how to try to
fill open subgoals. Neither changes P or its interpretation. A failed
strategy is an unsolved obligation. A proof program that returns a logical
value makes no runtime claim.

## Rules at the boundary

* A lemma with arguments x, hypotheses h : P and relational postcondition
  Q denotes ∀ x, P x → ∃ a, Q x a. For Unit replace the existential by
  the postcondition. Enclosing a body introduces variables and assumptions.
  Applying a lemma specializes the variables and discharges its premises
  in order. The same eliminations apply to a quantified local assumption.
* At goal P, an expression can close a block by providing Γ ; Δ ⊢ᴰ e : P.
  A returning block can close with a proof of ∃ a, Q a or by proving Q t
  for a stated term t. The latter elaborates to existential introduction.
  `by_contract!` closes the whole telescope at once. It remains the
  canonical image of a complete derivation.
* In an evidence position, `proof!(P, { c })` checks c at P. Under a
  binder the local result is abstracted over exactly the values and
  hypotheses on the path from the insertion point. Use it by specialization
  and implication elimination at that same path. An internal fact or a
  branch's assumption is never an output of the block.
* For a block guaranteed to return a logical value with postcondition Q,
  closing the block provides ∃ a, Q a. A consumer binding (a, ha) proves
  its continuation for **every** a and ha : Q a. An existential is
  insufficient for a runtime return operand or a claim of termination.
* A mathematical `let` substitutes a capture-free term. Binding evidence
  from `let`, `have`, an anonymous assertion or a local lemma uses cut.
  Establishing P before c requires P ∧ (P → wp c K). Both parts are
  mandatory even when the proof of the continuation ignores the hypothesis.
* Sequencing substitutes the WP of the continuation. The call rule is
  P x ∧ ∀ a, Q x a → wp (k a) K, using a checked existence commitment.
  Branches require a coverage proof and a proof per case. Matching does
  not grant recursion permissions.

## Local replacement

Fix the same Σ, Γ, Δ, D, binder interface and goal. A consumer can rely
on the stated result and on nothing internal to the subproof. Replacing
a checked supplier with another checked supplier of that judgment
preserves composability. This permits freshening, different local steps,
replanning and rebuilding the certificate. It gives no permission to a
solver to replace an author's expression in a fixed source file. Every
explicit step in that file still has to replay.

A direct permission restriction at the boundary limits the captured
facts and rules. It must also constrain an inline subproof. Newly proved
facts and freshly introduced assumptions belong to the inner scope.
Weakening in Δ transports facts through binders with the required shifts.
The program planner, the independent intent pass and the Alaya checker
each have a different job. The planner constructs scoped obligations, the
intent pass reconciles required sites, and Alaya validates the resulting
derivations against their actual contexts and allowed rules.

## Effect boundary

Pure evidence has the persistent Prop interpretation. Resource obligations
carry a pre-state and a return assertion in the resource logic. Replacement
there requires preservation of that transition and any frame. It cannot
copy permissions from a resource state into Δ. A partial correctness
statement about normal Rust returns provides no logical existence
commitment. Resource composition is restricted to the state and frame
rules in [Effect](../Svr/Proof/Effect.lean) and the checked borrow model.

[Replacing.lean](../Svr/Proof/Replacing.lean) defines `Refines new old`
by preservation of every checked continuation at every state. Two
providers of a common contract refine one another when called through
that contract. The bind rule requires refinement of the rest for every
possible result. The frame theorem transfers an existing client proof
to the new execution and its actual delivered state. In
[BorrowExperiment](../BorrowExperiment.lean), `replace_in_block`
applies to any client block for either provider. `nested_frame` uses
only the safe client's WP proof to establish the framed result for both.
The tie case still has distinct final memories.

[Composition.lean](https://github.com/Wybxc/Alaya/blob/edbb3cb15f62fef4e165b92a61caf6f144054ca4/Alaya/Program/Composition.lean) proves
`fact_equivalence`, `existential_equivalence`, `wp_bindAt`, `wp_cut`
and `replace_under` in Alaya's block semantics. The last theorem is
pointwise in every visible valuation and hypothesis. It checks the
replacement at the same postcondition. `inline` shows that an established
continuation works for this particular implementation too.
`no_choice_leak` refutes the converse. None of these semantic results
assumes that a compiler found a valid certificate.

[Plan.Context.coverage](https://github.com/Wybxc/Alaya/blob/edbb3cb15f62fef4e165b92a61caf6f144054ca4/Alaya/Program/Context.lean)
gives the corresponding decomposition for a tree of obligations. The
hole fixes the entire task index. The enclosing proof needs the new
subtree and all siblings along the path. The result is parametric in
the meaning of a task and assumes sound refinements. The concrete
planner and its binding and dependency checks are still separate.

## Checked examples

In [composition.rs](../crates/examples/src/composition.rs), a block in
an expression becomes a local contract. The planner uses cut, abstracts
the enclosing proof binders, and checks the body under the consuming
position's direct permissions. The scope ends immediately after that
instruction. A sibling cannot use the generated proof. The fixed
structural rules for cut, result binding, conditionals, registered
datatype elimination and relation composition are checked as assembly
dependencies. Explicit cover and theorem calls in a block also have to
respect the inherited permission list.

A whole-contract proof containing blocks still starts at the unopened
telescope. Only the administrative block introductions can precede it.
The standalone canonical certificate reader has no program environment.
Use the program reader for blocks.

`lake build CompositionBook` checks native exports and their axiom
footprints. `lake env python3 scripts/composition.py` compares the Rust
host to the source reader, invokes a fresh checker with an empty search
path and exercises malformed programs. The Rust parser and its binding
translation remain a frontend trust boundary.

## Replacement experiment

In the four-way test, the first argument of `Eq::trans` changes between
`_`, `Eq::symm(h1)`, `proof!(a == b, { ... })` and `bridge()`. The public
law, local lemma, solver and visible dependencies stay fixed. The
obligations inside the edited argument and the assembly may change.
Only the hole needs a search process. This is an end-to-end experiment.
The generic WP theorems above make no claim about the Rust parser.

## Calling a proof

A hypothesis such as `step : ∀ x, r x → s x` is used as `step(a, ha)`.
A local lemma or imported rule uses the same form. The declared telescope
determines which arguments are mathematical terms and which are proofs.
Elaboration specializes each universal and applies each implication.
A proof argument can itself be a block or a hole. The type of a term
argument constrains polymorphic instantiation. Ambiguous instantiations
need explicit type arguments. A named rule in an expression still needs
permission at that position.

In [witness.rs](../crates/examples/src/witness.rs), `let (a, ha) = unpack(r)`
binds a value and its postcondition in different namespaces. Only `ha`
can be supplied as evidence. The public signature and the universal
continuation check are unchanged. A scoped reference such as `h` in
`forall(|x: Nat| imply(x == x, |equal| h))` can use the extended
hypothesis list directly. Reusing a shared evidence step from an
ancestor produces one explicit weakening per edge. The canonical
`weaken`, `within` and `intro` operations retain their exact children.
This rule only applies to persistent logical judgments.

A registered cover supplies each arm's mathematical fields and a
premise. The last pattern component may name that premise. In
`evidence::cases`, `Left(hp)` and `Right(hq)` bind disjoint scopes and
call `left(hp)` or `right(hq)`. A conditional can use
`#[given(hp, hn)]` to name proofs of the positive and negative cases.
For a noninductive value match, `#[given(eq)]` on an arm names the
equation between the scrutinee and the constructor. An induction arm
has no such premise. The wire carries a name, with the proposition
recovered from the actual eliminator by Lean independently of the
Rust type information. `reverse_reverse` uses no annotations for
branch hypotheses and its script is unchanged.

## Replacement under a logical witness

[Two complete clients](../corpus/replacement/README.md) differ only in
the proof of `t(a)`. The reader can choose a short composition
`second(first(ha))` or expose the intermediate judgment.

```rust
let (a, ha) = found;
let ht: proof!(t(a)) = {
    let hs: proof!(s(a)) = first(ha);
    second(hs)
};
(a, ht)
```

The client has an arbitrary type A and predicates r, s and t. It receives
an existence proof, and two pointwise implications. The only retained
premises are `found`, `first` and `second`. The witness and `ha` enter
at the package pattern. Only `ht` crosses the inner block boundary.

### What the kernel checks

* [Intent.Frame](../Svr/Proof/Frames.lean) factors the actual independent
  interpreter. For any successful old reading there is a prefix, the
  complete old supplier and a suffix. Any new body read successfully at
  the same inner interface gives exactly the prefix, all new requirements
  and the suffix. The boundary includes scope, values, facts, local
  declarations, goal, permissions, registry and remaining interpreter
  depth. A nested proof argument additionally has one identified consumer.
  The rules compose through local functions, embedded arguments, mathematical
  and proof bindings, package elimination and lexical restrictions.
  A whole-contract reflection has its own entry in the interpreter.
* [Accounted.replace](../Svr/Proof/Replacement.lean) uses the old account
  and checks for each new leaf. It derives an account for the edited
  program with the same semantic root, without requiring a successful
  reading of the new outer program. The source interpreter must read the
  new inner body at the designated position. Every new obligation must
  hold in the same library and satisfy the chosen evidence condition.
  One such condition is `ClosedLeaf`. Here the path must match the claim
  name and `Refine.work` must elaborate the actual scoped evidence to a
  fixed certificate.
* [Intent.align_iff](../Svr/Proof/Alignment.lean) states the exact success
  conditions for the real order reconciliation. For well-named source
  jobs, the planned jobs must be a permutation with no duplicate paths.
  `aligned` also recovers the original position of each installed lemma.
  Branch registration order can differ from author order.
* `CheckedJobs.submit` starts with checked closed jobs, their source
  reading, a successful plan with those jobs up to permutation and unique
  paths. It recovers the actual no-search answer sequence and the entire
  `review` action including installation and source certification. No
  separate solver answers or alignment premise are needed. At unchanged
  jobs `FixedAnswers.agree` gives identical leaf certificates. Given a
  successful Alaya validation run, `FixedAnswer.replay` transfers the
  action, exact quotation and authorization of every direct reference.

[ReplacementBook](../ReplacementBook.lean) freezes the two Rust lowerings,
checks that they share the same surrounding code and registry and
instantiates the frame under an existential binder. The local proof uses
the old account and precisely the new leaf judgments. The kernel reduces
`Refine.work` on both the original and added jobs to prove `ClosedLeaf`
for the recombined list. Both programs also
run independently through `explicitBook`. The proof of the common formula
uses the installed output. The program input contains no solver receipt.
The [corpus test](../scripts/styles.py) compares these inputs with fresh
Rust lowerings, replays under an empty executable path and rejects stale
or altered evidence.

### Which checks still run

The logical root of `Accounted` means `Claim.holds`. A proof of this
mathematical judgment cannot authorize a rule. Each new assembly has its
own private leaf identities and must be validated against its own list.
In this example the external assembly rules stay `proof.cut` and
`proof.obtain`, all leaf rule lists stay empty and the new assembly
certificate changes. The original one cannot be substituted.

The frame result does not assert that arbitrary edited Rust parses, that
the new planner succeeds, or that publication is infallible. If a change
alters which call headers are projected into the registry, one must
establish a common interface or check the two programs separately.
The experiment keeps site positions fixed. Adding a line can change
those positions and generated names. A different layout still has to
be checked against its own source. Resource substitution uses the
separate framed rule above.

## Replacing a branch

In the [filter comparison](../corpus/transport/README.md) the two
relevant functions are [chain.rs](../corpus/transport/chain.rs) and
[local.rs](../corpus/transport/local.rs). Both use list induction and
a test of the head. Only the `false` branch changes. In the second
file the author names the equation `dropped` and uses it in a second
calculation. In that scope the visible facts are exactly `excluded`,
`total`, `split`, and `ih`. A proof of `included` is available only
on the other side of the match.

[Branches](../Svr/Proof/Branches.lean) factors the actual reading of an
eliminator. Its fixed input includes the label, number of fields, name
of the branch fact and both lists of neighboring arms. `caseScope`
checks coverage and determines the context without access to the
selected body. For a cover it reads the registered premises. Structural
induction uses the original scrutinee, generalized telescope and smaller
fields. Calls check their arguments before exposing a fresh fact or
package. `Frame.siblings`, `branch`, `structural` and `afterCall` keep
the surrounding obligations in order, including any premises of the
chosen cover or call.

[Location.find](../Svr/Proof/Location.lean) accepts a proposed path into
an opened proof function. The supported moves are a case label and
the continuation of a restriction, call, mathematical let, establishment
or package elimination. It returns a term carrying two proofs. Plugging
the old body back gives the original code. The location also carries
a frame at the derived reader. The frame is conditional on a successful
old reading, so finding a location alone says nothing about acceptance.
For a closed program, `Location.program` lifts the frame to `schedule`
when the outer form still opens the public telescope.

[BranchBook.recombine](../BranchBook.lean) uses the original account and
the eight new leaf judgments. The six old tasks are a nonempty interval
in an account with distinct requirement names. `Accounted.replace_segment`
uses the name of the first task to prove a unique position. Here it
gives exactly the original first twelve tasks followed by the eight new
ones, equal to the new planner's full list. The general `replace` result
still covers empty positions without identifying a unique offset.
The names, closed elaborations, context, surrounding program and common
registry are checked in Lean. The assembly's private references change.
The semantic root used for recombination grants no permissions to this
assembly. Both actual programs undergo independent validation.

The negative control first checks the old account under fresh temporary
names for its actual kernel judgments. The same judgments paired with
the edited source must then fail for mismatched obligations. Fresh Rust
lowering must match both frozen inputs. Tests include an out-of-scope
branch premise, an incorrect but unused assertion, reversal of the
named equation and an attempt to use an excluded induction fact.
