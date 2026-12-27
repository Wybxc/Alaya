# How the proof language fits together

An Alaya project can start with one Rust dependency and a single theorem.
Add a model when the theorem needs to talk about a Rust type. Add a
contract when callers need to rely on an operation. Establishing that
the operation implements the contract also requires an interpretation of
its execution and resources.

## What do I write?

| Goal | Write | Example |
| --- | --- | --- |
| State and prove a fact | A function in `#[alaya::module]` that takes and returns proof values | [Forward an existential without choosing a witness](../examples/proofs/src/values.rs) |
| Verify a pure function | A `#[spec]` free function with `#[ensures(...)]` and optional `#[requires(...)]` | [Maximum and its caller](../examples/pure/src/lib.rs) |
| Use mathematical evidence for a Rust operation | `#[using(module::lemma(arguments))]` on a specified function | [Scaling a key and its bounds](../examples/search-tree/client/src/lib.rs) |
| Give a predicate a reusable name | `#[alaya::logic]` and an explicit `definitions(...)` list | [Two bounds and their conjunction](../examples/proofs/examples/definitions.rs) |
| Describe the mathematical value of a Rust type | `impl Model` with an associated `Value` and a `#[model]` projection | [An expression and its logical constructors](../examples/expressions/src/model.rs) |
| Describe an extra resource | `impl Ownable` with a `#[predicate]` | [Boxes and exclusive loans](../crates/alaya/src/spec/instances.rs) |
| Give several implementations the same contract | A `#[spec]` trait with ghost members and shared method clauses | [Select and Combine](../examples/contracts/src/selectors.rs) |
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
  [Pure MIR](../crates/cargo-alaya/src/pure) lowers typed clauses and
  finite control flow for any selected package. Reviewed SVR
  [program adapters](../crates/cargo-alaya/src/review) connect the
  supported examples to typed operations and concrete callees.

The [extension guide](extending.md) maps language changes to the Rust and
Lean modules involved. `Alaya.Language` exposes verification and linking.
`Alaya.Language.Metatheory` collects the results about the verifier.

## What has been proved?

[Alaya.Language](../Alaya/Language) checks proof programs against a fixed
basis and permissions. Each step creates an obligation. An authored step
must stand on its own even if a solver could prove the final conclusion.
See [source recovery and its scope](programs/completeness.md).

[Pure functions](programs/pure.md) share a fixed semantics in the Alaya
package. Every contract is checked against a weakest precondition.
The [project host](../Alaya/Cli.lean) replays the named proof archives
under its own interpretation. An [integer predicate](programs/pure.md#share-a-predicate-with-a-proof)
can be shared by mathematical statements and program clauses.
[Predicate binding](../Alaya/Program/Predicate.lean) checks its interpretation
against the denotation of the complete definition in the kernel.
Only a checked public theorem can justify
[a fact about the inputs](../Alaya/Program/Evidence.lean).
[An execution theorem](../Alaya/Program/Run.lean) connects this modular
proof to a deterministic interpreter that calls the verified bodies.

[Self-verified Rust](../svr) adds the interpretation of specific Rust types,
runtime fragments, borrows and links. This is a separate Lean package
that imports Alaya. Pure proofs need neither Noel nor the Rust compiler.
The two packages share the same evidence and checking machinery.

The [module interface](../Alaya/Language/Linking/Interface.lean) and
[archive verifier](../Alaya/Language/Linking/Archive.lean) are independent of
the program package. A new logic library can define its own native types
and rules, publish Rust proofs and verify a client in another crate.
See [the search-tree example](../examples/search-tree).

Inside the program package, [`Svr.Execution`](../svr/Svr/Execution)
connects logical blocks to operational effects. [Checkers](../svr/Checker)
select the interpretation. [Compiler fixtures](../svr/fixtures) record
reviewed Rust inputs. [Worked proofs](../svr/proofs) keep the independent
theorems near the evidence they consume. Importing the library does
not run the example acceptance suite.

At the command line, start with `cargo alaya` in your package. Cargo's
usual selectors choose what to compile. `--module` narrows an active
proof and `--no-search` requests explicit steps. A change of target
flags preserves the selected target's proof obligations. The
[verification command](compiler.md) does not execute a target program
to discover its mathematical definitions or type models.

Use [`cargo alaya inspect`](compiler.md) to see what rustc selected.
An inspected declaration alone carries no proof. For a new execution
fragment, supply a semantics, a correspondence check and a provider
theorem. The [existing type models](programs/models.md) show all three.

[Example index](../examples) · [Acceptance guide](testing.md) · [Repository history](programs/repositories.md)
