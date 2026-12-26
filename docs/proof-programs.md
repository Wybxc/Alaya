# Writing proofs in Rust

Read the [collection and expression proofs](../crates/examples/src/core.rs), the
[local reasoning examples](../crates/examples/src/reasoning.rs) and the
[lambda calculus](../crates/examples/src/stlc.rs). The three stages have
distinct semantics.

* Runtime functions such as `simplify` run as ordinary Rust.
* A proof module describes mathematical values, obligations and the flow of
  local knowledge. Returning a logical value establishes an existential.
* Host Rust implements the [Solver](../crates/proof/src/search.rs) trait and
  can use Alaya tactics, caches or other algorithms to propose certificates.

The annotation on a module embeds its exact source in the host crate.
A separate driver parses one module per file with syn, resolves lexical
binders and uses Alaya declarations to infer typed terms. Unsupported
instructions fail elaboration. The build runs the host and the file driver
on the same collection proofs and compares their results. Rust compilation
does not establish any of the theorems.

## Replay

```sh
lake build
bash scripts/proofs.sh
```

For one file after the build, the sequence can be inspected at each step.

```sh
mkdir -p out/read
.lake/build/bin/svr-proof catalog > out/read/profile.json
target/debug/svr-elab out/read/profile.json crates/examples/src/core.rs > out/read/book.json
.lake/build/bin/svr-proof plan out/read/book.json > out/read/jobs.json
target/debug/svr-solve out/read/jobs.json > out/read/answers.json
lake exe svr-proof check out/read/book.json out/read/answers.json
```

Use `--profile stlc` before each Lean subcommand for the lambda calculus.
[ProofBook](../ProofBook.lean) and [LambdaBook](../LambdaBook.lean) also
install the saved proofs at independently written native theorem types.
They work with no Rust process. The suite exercises the negative paths in
[proof_tests.py](../scripts/proof_tests.py) and [stlc_tests.py](../scripts/stlc_tests.py).

## An independent induction

The standard catalog excludes the upstream `List.append_assoc` rule before
elaboration, search and validation. `ProofBook` compares the requested law
to the upstream proposition, requires an actual `List.induction` step and
injects the original rule under its own ID and under a second ID as two
negative controls. Both are rejected on the statement. The public Rust
proof recurses on the tail and uses the defining append equations.
`reverse_append` then calls this checked result. `reverse_reverse` composes
the helper with its own induction hypothesis.

## Adding a polymorphic family

[The tree profile](../Svr/Tree/Registry.lean) imports Alaya's polymorphic
Tree and its denotation of size by folding. It registers both fold equations
and the induction principle by quoting native theorem types with `rule%`.
The [baseline test](../Svr/Baseline.lean) separately checks the exact binder
positions of the induction schema. The [Rust proofs](../crates/examples/src/trees.rs)
use the same match and recursive-call elaboration as the list and expression
proofs, plus one explicit commutativity fact for the size result.
[TreeBook](../TreeBook.lean) checks both native statements. The general
validator, semantics and Rust elaborator require no additional cases for
Tree. Use `--profile trees` with `svr-proof`.

A proof program can leave the choice of evidence open, fix some of its
steps or supply it completely. [Evidence expressions](expressions.md)
describes these choices, how to disable search, and the exact statement of
the quotation theorem. These choices preserve the contract and its WP.

## From contracts to proofs

A law with parameters x, precondition P and result relation Q denotes
`∀ x, P x → ∃ r, Q x r`. Unit omits the trivial result binder. A call first
establishes every precondition. Its continuation has to handle every result
allowed by Q. The [semantic model](https://github.com/Wybxc/Alaya/blob/edbb3cb15f62fef4e165b92a61caf6f144054ca4/Alaya/Program/Basic.lean) lowers finite
programs to Alaya blocks, inherits their weakest-precondition theorem and
derives the two assembly rules for cut and existential elimination.
In particular `wp (invoke c valid x rest) K` is equivalent to
`c.pre x ∧ ∀ r, c.post x r → wp (rest r) K`.

| Source | Logical effect |
| --- | --- |
| `let y = value;` | Capture-free abbreviation in the lexical environment |
| `have!(h, p);`, `assert!(p);` | Establish p, then continue under p. Both premises are required |
| `let h = lemma(x);` | Name a fact or open a witness with its postcondition |
| `lemma(x);` | Keep the same postcondition as anonymous knowledge |
| Local theorem | Check its body first, grant its contract in the remaining scope |
| `match` | Instantiate the registered elimination theorem and discharge every arm |
| `if p` | Use a registered classical cover for a logical proposition |
| `#[decreases(t)]` | Generalize the other parameters, allow calls on proved recursive fields |
| `calc!` | Require each line, check endpoints, compose via the registered transitivity theorem |
| `show!` | Establish a named intermediate fact and close the postcondition with that fact available |
| `return value` | Prove the postcondition at this witness. An empty Unit arm still needs a proof |
| `#[using(...)]` | Restrict direct references and selected local facts. An unused permission is legal |
| `#[by(solver)]` | Select a host strategy without changing the proposition |

The general well-founded rule in [Recursion](https://github.com/Wybxc/Alaya/blob/edbb3cb15f62fef4e165b92a61caf6f144054ca4/Alaya/Program/Recursion.lean)
requires a strict decrease at every recursive use. This surface supports
structural recursion through registered eliminators. Ordinary matches
hide inductive premises. Nested matches can also use registered covers
with fresh variables and hypotheses. Branches are terminal in this version.
Pure conjunction can be projected in local knowledge. [Boundary](../Svr/Proof/Boundary.lean)
proves how the same logical calls compose with the simplifier and with a
specific spatial ownership transfer. A Noel assertion cannot enter this
duplicable context as a freely reusable permission.

## A resource-sensitive continuation

[Sequence](https://github.com/Wybxc/Alaya/blob/edbb3cb15f62fef4e165b92a61caf6f144054ca4/Alaya/Program/Sequence.lean) plugs a value continuation into an
Alaya block, handling fallthrough and early return separately. Its
`wp_bind` theorem supplies the sequencing law for [Effect](../Svr/Proof/Effect.lean).
An effect has an executable operation and a logical block on descriptions
of the initial and final states. Its proof must connect every successful
WP to an actual return and a path of legal [borrow transitions](../Svr/Borrow/Advance.lean).
A call uses the same `Contract` and `invoke` as a pure program. Its
continuation must work for every permitted value and successor state.
A branch threads the chosen state's description to the common continuation.

Noel interprets the permission separately. `Effect.frame` takes a single
initial ownership assertion and an arbitrary disjoint frame. It transfers
the permission to the actual result and preserves the frame.
`Effect.cannot_duplicate` rules out owning both ends of any such path.
The effect model covers one changing allocation. Descriptions, including
old copies of a state or a loan name, grant no authority. Actual primitives
must also enforce the checks for the Rust operations being modeled.

The [scope theorem](../Svr/Borrow/Scope.lean) applies to any checked body
built under this discipline. It recovers the original parent stack,
permanently resolves the child, and rules out reopening it. The
[controls](../Svr/Borrow/ScopeTest.lean) include two nested returns, a
suspended load, a missing and a duplicate return, a leaked name, and an
erased false assertion even when execution succeeds.

## Independent reconstruction

The verifier owns the current program, profile and linked rules. It runs
[plan](../Svr/Proof/Plan.lean) again, reconstructs scopes and creates an
Alaya claim for each obligation, with a stable path, source position,
direct permissions and solver hint. Search gets a copy. Evidence contains
only IDs and Alaya derivations. A previous declaration becomes usable
only after replay. No declaration can refer to its own theorem by name.

Every leaf is checked separately against its current context. A checked
open judgment is exported by converting its type environment to explicit
polymorphic binders in the Lean kernel. The reconstructed derivation
instantiates these facts and discharges their scopes. The verifier requires
every leaf to be reachable, checks the assembly against the original
statement and produces a second kernel theorem of type `Covered` containing
the root and all required judgments. The transitive axiom audit covers both.

A second interpreter, [Intent](../Svr/Proof/Intent.lean), walks the frozen
Proof IR in source order. It has no access to the derivation builder or the
solver's answers. It reconstructs lexical term substitutions, the obligation
for each assertion and calculation line, call premises, local bodies and
all branch exits. Each requirement fixes the types of every binder and the
names, order and formulas of the hypotheses visible under `using`. Constructors
supply field types, registered covers supply the local assumptions, and
recursive references must select a declared smaller field. This interpreter
also reconstructs stable paths, sites, solver names and global permissions. [Accounted](../Svr/Proof/Account.lean) includes the
actual program and the projected registry in its type. The kernel reduces
the independent schedule, compares it to the checked jobs, then checks
`Covered` again in source order. `Accounted.all_required` extracts the
checked judgment corresponding to any listed source requirement.
`Accounted.obligations` gives the semantic assertion directly. For every
item of the program's schedule, the linked library satisfies its typed
sequent. The intermediate planner state disappears from that conclusion.

[The kernel tests](../Svr/Proof/AccountTest.lean) check several genuinely
provable programs with the same final theorem. A theorem proved with an
assertion deleted, replaced, relocated or subject to a different solver
policy still has to be rejected for the original program. The controls also
rename and swap hypotheses while repairing the candidate's solver hints.
Two more tests attach a checked induction to a traversal with a missing arm
or a call on the original list. They bypass the diagnostic check and demand
a kernel type mismatch.

The parser, profile selection and source-to-program mapping are explicit
frontend boundaries. The Lean planner is executable verifier code. The
WP laws justify the assembly operations. There is no general verified
compiler theorem for the parser or planner. CI re-extracts the frozen IR
and checks the intended public mathematical statements independently.

## What the author chooses

The reversal proof displays the helper call and the smaller list. The
filter proof displays the predicate split and two different order steps.
Expression substitution displays the two recursive subterms and the
changed environment in its signature. These decisions were previously
interleaved with local handles, dynamic syntax construction and manual
quantifier introduction. The current proofs keep the mathematical choices
and leave binder management, normalization and routine rewriting to the
planner and the solver.

The STLC profile registers a new syntax and a cover for application
reduction. Its object language is the full compatible one-step closure of
beta on typed lambdas with de Bruijn variables, including reduction under
a binder. Lean supplies weakening and inversion. Rust proves simultaneous
substitution for arbitrary source and target contexts and preservation
for every one-step reduction. The beta branch uses the substitution export.
`openBeta` checks an open argument going under another lambda and
`noCapture` rules out the captured result for differing types.
