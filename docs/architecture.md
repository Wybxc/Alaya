# How SVR verifies Rust

[Self-verified Rust](../Svr.lean) is the host. [Alaya](../Alaya) checks
mathematical proofs and [LifetimeLogic](../LifetimeLogic) tracks exclusive
permissions. Each library builds on its own. SVR combines their results
at program points in the graph selected by rustc.

## What depends on what?

| Module | Owns | Inputs |
| --- | --- | --- |
| [`Alaya.Logic`](../Alaya/Logic.lean), [`Alaya.Proof`](../Alaya/Proof), [`Alaya.Language`](../Alaya/Language) | Proof terms, scope, plans, evidence and checked mathematical rules | A verifier-selected interpretation |
| [`LifetimeLogic`](../LifetimeLogic.lean) | Loan names, nested permissions, suspension, restoration and observations | Abstract tokens and storage ranges. [Noel](../LifetimeLogic/Noel.lean) is a separate import. |
| [`Svr.Rust`](../Svr/Rust/CFG.lean) | Machine ranges, places, statements, basic blocks, calls, program points and loan facts | Data from the pinned Rust compiler |
| [`Svr.Spec`](../Svr/Spec) | Relational contracts, ghost predicates and candidate summaries | Input and output layouts, mathematical interpretation and normalized program |
| [`Svr.Program`](../Svr/Program) | Symbolic blocks, WP, permission replay, executable semantics and adequacy | Rust data, the elementary [contract relation](../Svr/Spec/Contract.lean) and lifetime logic |
| [`Svr.Link`](../Svr/Link) | Checked call environments and runtime traces | Previously verified providers |
| [`Svr.Verification`](../Svr/Verification) | Input validation, theorem application, pointwise VCs and checked declarations | Program semantics, checked facts and proof scripts |
| [`Svr.Verify`](../Svr/Verify.lean) | Project-specific entry point for proofs and programs | A fixed basis and the project's compiled Lean modules |

The basic contract relation has no program imports. Predicate binding and
summary inference use the scalar semantics. The program logic can therefore
depend on the relation without depending on the verifier. Alaya has no
dependency on SVR. Its mathematical [cut and witness rules](../Alaya/Logic.lean)
work without an executable block, a Rust type or a borrow checker.

## Follow a Rust body

1. The [Cargo driver](../crates/cargo-alaya/src/verification/collect.rs)
   discovers function and method bodies in the selected units. It records
   an obligation for each executable definition, including those with
   no attributes. [Optional contracts](../crates/cargo-alaya/src/spec)
   are typechecked separately in HIR.
2. The [borrow checker callback](../crates/cargo-alaya/src/rust/borrowck.rs)
   runs rustc's normal query and obtains MIR with its own borrow set
   and region inference context. The [extractor](../crates/cargo-alaya/src/rust/mir.rs)
   assigns each statement and terminator a point `(basic block, index)`.
   Reservations, two-phase activations and NLL endpoints use those points.
   At each proof marker, rustc's move paths and initialization analysis
   determine which fields in scope the proof may read.
   [Inline scripts](../crates/cargo-alaya/src/verification/inline.rs) have a
   separate table, keyed to the marker's compiler identity.
3. The [linker](../crates/cargo-alaya/src/link.rs) closes workspace calls
   by rustc definition identity. The artifact carries the graph, loan facts,
   clauses, scripts and proof libraries. A stale provider artifact cannot
   stand in for the current Rust definition.
4. [Translation](../Svr/Program/Lower.lean) explores normal control flow
   from entry. Each path tracks initialization and a [permission state](../LifetimeLogic/Permissions.lean).
   A two-phase reservation still permits reads through the parent until
   activation. Active loans exclude overlapping parent access. A requested
   end can release a loan only after all children end. At a join each
   incoming path retains its own state. An inline read must pass both
   the marker's visibility check and the current permission check.
5. The [checker](../Svr/Verification/Check.lean) proves each function against
   its specification. A provider contributes only its verified contract to
   logical callers. [Execution](../Svr/Program/Run.lean) invokes the actual
   linked body. A kernel equality connects the decoded graph to the code
   used for both operations.

## What does a VC mean?

A [`Block`](../Svr/Logic/Block.lean) describes logical steps, including
branching, local evidence and return. A [`Contract`](../Svr/Spec/Contract.lean)
relates an input to permissible outputs. The [weakest precondition](../Svr/Logic/WP.lean)
`wp body K` says what must hold to return with `K`. A call requires
`pre x ∧ ∀ y, post x y → K y`. The checker must handle every permitted
return. Its caller cannot depend on a private implementation choice.

At `proof! { ... }` the goal is the WP of the remaining body under
the path assumptions and current store. A local assertion of `P`
requires `P ∧ (P → wp rest K)`. The [proof rule](../Svr/Program/Point.lean)
leaves the executable state unchanged. [Erasure](../Svr/Program/Run.lean)
preserves execution. The [examples](programs/pure.md#prove-a-condition-at-a-statement)
show how to inspect the VC and prove facts by name.

The common [`Semantics`](../Svr/Logic/Semantics.lean) relates a logical
block to actual runs, any required protocol transition and a determinism
proof. Its adequacy theorem yields a successful run whenever the WP holds.
The [scalar interpreter](../Svr/Program/Run.lean), [owned visitor](../Svr/Validation/Runtime/Correct.lean)
and [resource effects](../Svr/Validation/Resource/Effect.lean) implement this
interface. Each supplies its own execution relation.

## What do I write?

| Goal | Write | Example |
| --- | --- | --- |
| State and prove a fact | A function in `#[alaya::module]` that takes and returns proof values | [Forward an existential without choosing a witness](../examples/proofs/src/values.rs) |
| Verify a pure function | Ordinary Rust, optionally with `#[alaya::requires(...)]` and `#[alaya::ensures(...)]` | [Maximum and its caller](../examples/pure/src/lib.rs) |
| Use mathematical evidence for a Rust operation | `#[using(module::lemma(arguments))]` on a specified function | [Scaling a key and its bounds](../examples/search-tree/client/src/lib.rs) |
| Give a predicate a reusable name | `#[alaya::logic]` and an explicit `definitions(...)` list | [Two bounds and their conjunction](../examples/proofs/examples/definitions.rs) |
| Describe the mathematical value of a Rust type | `impl Model` with an associated `Value` and a `#[model]` projection | [An expression and its logical constructors](../validation/programs/expressions/src/model.rs) |
| Describe an extra resource | `impl Ownable` with a `#[predicate]` | [Boxes and exclusive loans](../crates/alaya/src/spec/instances.rs) |
| Give several implementations the same contract | A `#[alaya::model]` trait with ghost members and shared method clauses | [Select and Combine](../examples/contracts/src/selectors.rs) |
| Use another crate's theorem | Import the public mathematical interface and supply the required evidence | [A client with explicit arguments](../examples/limit-client/src/direct.rs) |
| Write a custom proof search procedure | Implement `Solver` and return evidence for the requested statement | [Bounds](../examples/limits/src/verification.rs) |

A proof parameter is a value. A caller supplies the proof it intends to
use. The same convention applies to a local lemma and an imported one.
Destructuring an existential introduces a scoped witness. A Rust call
returns an actual operand. To relate the two, the verifier must check the
[execution trace and the provider](programs/cross-crate.md).
A field projection needs the corresponding [loan authority](programs/borrowing.md)
before it can be used to justify a write.

Keep mathematical names near the type or proof that gives them meaning.
The [module attribute](language.md#name-a-predicate) chooses which
definitions are in scope. A definition contributes its checked body.
A lemma also needs a derivation. A program contract additionally needs
a proof that the implementation meets it. Keeping those checks separate
lets a client use a law without reading a provider's private code.

## What is shared?

- [`alaya`](../crates/alaya) is the public Rust API. Its `language` and
  `spec` features can be enabled independently. Disabling default features
  keeps the certificate and tactic API.
- [`alaya-core`](../crates/alaya-core) provides the catalog, terms,
  proof programs, elaboration, search and evidence. A ghost member and
  a proof term use the same mathematical resolver. This crate does not
  import the compiler, example programs or resource semantics.
- [`alaya-macros`](../crates/alaya-macros) captures the selected module
  and declaration tokens. Trait specifications reuse the core resolver.
  Free function clauses use a separate, never called Rust function so
  rustc can resolve constants and check operand types.
- [`cargo-alaya`](../crates/cargo-alaya) is the only Rust crate linked
  to rustc internals. The driver sees the target selected by Cargo,
  including its feature flags, expanded modules and resolved types.
  [Proof archives](modules.md) separate public signatures from the evidence
  a client must replay. Cargo package metadata selects the Lean interpretation.
  [Rust extraction](../crates/cargo-alaya/src/rust) preserves typed
  control flow for any selected package. Reviewed SVR
  [program adapters](../crates/cargo-alaya/src/validation) connect the
  supported examples to typed operations and concrete callees.

The [extension guide](extending.md) maps language changes to the Rust and
Lean modules involved. `Alaya.Language` exposes verification and linking.
`Alaya.Language.Metatheory` collects the results about the verifier.

## What has been proved?

[Alaya.Language](../Alaya/Language) checks authored mathematical steps
against the selected basis and permissions. See [source recovery and its
scope](programs/completeness.md). A [project host](../Svr/Verify.lean)
replays named proof archives under that same interpretation.
[Predicate binding](../Svr/Spec/Predicate.lean) checks a ghost predicate
against the denotation of its complete definition in the kernel.

For a [supported Rust function](programs/pure.md#what-is-supported),
[`Translation.implements`](../Svr/Program/Adequacy.lean) proves that the
decoded and linked program returns and satisfies the postcondition on
every legal input. The correspondence between the Rust source and this
graph depends on rustc and the driver. Loan events are compiler inputs.
Lean checks their permission transitions. It does not derive rustc's
region inference from Rust source.

[Concrete models](../Svr/Validation.lean) add theorems for particular
representations and providers. The [borrowing experiment](programs/borrowing.md)
adds a spatial interpretation with frame rules. Its guarantees go beyond
the finite scalar graph and apply to the linked implementations it checks.
[Fixtures](../validation/fixtures) and [worked proofs](../validation/proofs)
are inputs to these checks.

[Example index](../examples) · [Test guide](testing.md) · [Repository layout](programs/repositories.md)
