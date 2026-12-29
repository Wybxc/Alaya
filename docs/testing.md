# Checking a language change

Use [`cargo alaya`](compiler.md) for an ordinary verification run. The
[acceptance groups](../scripts/verify.sh) are independent.

| Command | Checks |
| --- | --- |
| `cargo alaya verify examples` | Every target under `examples/`, the [Rust guide snippets](../validation/tests/guides.py) and the source-linked recursive models |
| `cargo alaya verify proofs` | Kernel, Rust bodies, permission replay, inline VCs, proof modules, source recovery and solver boundary |
| `cargo alaya verify core` | SVR extraction, Rust and Lean integration, executable proofs, borrowing and replay |
| `cargo alaya verify links` | Independent search-tree library, archive integrity, offline Cargo snapshots, public contracts, stale and substituted providers |
| `cargo alaya verify compiler` | Cargo selection and isolated mutations of typed models, call bindings, return operands and visitors |
| `cargo alaya verify comparison` | Alternate SVR presentations and logical witness cases |
| `cargo alaya verify extended` | Release binary comparison and additional Alaya language experiments |

The first five run in parallel in CI. A bare `cargo alaya verify` runs
the same five locally in sequence. The last two are available on demand.

Use `cargo alaya verify compiler` to check target selection without Lean.
The [downstream workspace](../validation/scripts/compiler.py) reuses one Cargo
cache across feature changes, an excluded dependency becoming a root,
a same-name library and binary, and `cfg(test)` builds. The program
checks also protect `--lib` from a broken sibling binary and check that
JSON reports a failed build for rejected contracts.
The [discovery tests](../validation/tests/test_examples.py) create both
a virtual workspace and one whose root is a package. The proofs group
checks that the runner finds each member and rejects an empty library,
a loop and a failed assertion even when the other library verifies.
It also checks that an error in a downstream crate highlights the exact
`auto` token, even after multibyte source text.
The [verification controls](../scripts/verification.py) start with a
plain library without Alaya dependencies. They check release-mode overflow,
unannotated methods and callees, moves and reinitialization at proof sites,
two-phase borrows, precise diagnostics and published artifacts. They reject
malformed graphs, loan facts and proof references. They also change the
Rust provider behind a stable interface, corrupt a cached proof and
attempt to link a different client body to a compiled theorem. The proofs group also
requires strict coverage of the release-mode inline example and both
borrowing providers.
The [permission tests](../SvrTest/Permissions.lean) check exclusive
reborrows, release order, disjoint fields and sealed projections in Lean.

The [pure function checks](../scripts/programs.py) run the installed-style
subcommand in a new package, mutate implementations and preconditions,
then replay and corrupt an exported program independently.
The cross-crate call test shares a callee through two paths. A weaker
guarantee must fail in the client and a changed implementation must fail
in the library. An unrelated loop is rejected when the library is selected.
A separate client increments a counter with a private field twice.
The checks reject missing overflow bounds, a substituted model and a
same-named runtime method in place of the ghost projection.
They also exercise a proof from a renamed dependency, reject a branch
that violates the lemma's premise and prevent reuse of a stale interface
after a provider failure under `--keep-going`. Errors in an imported
proof must highlight the provider's evidence in both a proof client and
a program client. A focused client rejects
a provider hidden by `cfg` while allowing a snapshot named by file path.
The ordering case splits a
trait, its implementation and its client across three crates. Substituting a
proof for the opposite order or weakening the implementation's conclusion
must fail, with the latter diagnostic pointing at the authored law.
Changing the selected predicate must also change the program obligation.
The same check applies to a renamed `#[logic]` predicate in another crate.
Removing a dependency from its artifact or substituting an ordinary
function with the same Rust type must fail.
[The kernel test](../SvrTest/Program.lean) replaces non-strict ordering
with strict ordering of the same type and requires rejection.

For individual language experiments, build the two independent executables once. The Python drivers use only the
standard library. Run from the checkout with the default Cargo target directory.

```sh
lake build alaya-proof
cargo build --locked -p alaya
lake env python3 scripts/controls.py
lake env python3 scripts/derivations.py
lake env python3 scripts/placement.py
cargo alaya -p proofs
```

| Change | First check | What a passing check establishes |
| --- | --- | --- |
| Lowering, scopes, permissions, holes | `controls.py` | Counterexamples reach the expected phase. A valid last line cannot hide a bad step. A solver cannot silently replace assigned evidence. |
| Source writer or independent reader | `derivations.py` | Six standalone derivations generate Rust modules. Cargo accepts them. The reader recovers the fixed claim, ordered allowlist and original certificate without search. |
| Congruence inference | `placement.py` | Rust agrees with exhaustive Lean enumeration on success, ambiguity and failure. The script compares assigned operands and actual hole targets. |
| Proof expressions and induction | `python3 scripts/books.py` | Rust examples elaborate afresh and Lake tracks each independently stated theorem and its inputs. All ordinary proofs in this group are closed. |
| Definitions and goals | `cargo test --locked -p alaya --test math --test language` | Descriptors, syntax trees and module signatures resolve to the same logical terms. Abstract members still require actual definitions. |
| Local mathematical imports | `cargo alaya -p proofs --example definitions --no-search` | The compiler resolves the Rust paths and Lean checks both uses of the imported bodies without a solver. |
| Lightweight API | `cargo check --locked -p alaya --no-default-features` | The library can be used without the module front end. |

Pull requests and pushes to main also run `lake build`, `lake test`,
the Rust tests, formatting, Clippy and a request from
Lean answered by a Rust solver. To exercise implementation-specific
experiments, select **extended** when dispatching the workflow or run locally.

```sh
cargo alaya verify extended
lake exe proofBench 0 100
```

The extended suite compiles a [Rust program](../tests/programs/dispatch.rs)
in release mode and verifies its annotated function without search.
An [independent runner](../tests/programs/Dispatch.lean) executes the
exported IR for all 393,216 inputs (two `i8` values, a boolean and a
three-way enum). It compares both outputs with the release binary.
A [second runner](../tests/programs/Borrow.lean) checks the selected field,
visible writeback and nested results for 729 inputs per provider.
This exercises the translation of signed match values, branches,
tuple fields and an integer newtype with a named field. It tests this compiler boundary on one complete finite
domain and leaves the general correctness of MIR extraction open.

The language experiments check replacement, placement under binders, captured
induction hypotheses, mixed solver and authored work, and agreement of
explicit and inferred arguments. They share no theorem fixtures with the
default group. Run them when changing those mechanisms. Benchmarks and counts
of certificate nodes are measurements and have no pass threshold.

## Incremental Lean tests

Import each new Lean test in [AlayaTest.lean](../AlayaTest.lean). Running
`lake test` follows the same imports as a focused build. This lets the
wire examples depend on the wire fixtures and the saved theorem depend
on the proof fixture independently. A directory glob on the parent library
would build both under the parent's dependencies and miss input changes.

The [shared axiom check](../Alaya/Language/Audit.lean) looks up installed
declarations and checks their transitive kernel dependencies. A missing
theorem or an axiom outside `propext`, `Quot.sound` and `Classical.choice`
fails the build. This also runs in the isolated provider and client
modules, independent of Lean's log format.

## Independent replay in one process

[KernelBatch](../scripts/replay.py) sends the scope, permission and
derivation checks to the [proof checker](../Checker/Language.lean) with
no solver on its executable path. The checker loads the standard Lean
imports once. Each request starts with that original environment and
fresh elaboration state. The batch finishes all requests and returns
a failing status if any request fails. The tests check every result,
including the reason for each rejection and a valid replay after failures.

## Retiring tests

Keep one fast witness for each independent correctness property and a
counterexample for each trust boundary. Move a slow comparison out of
routine acceptance if an independent theorem already checks the same law.
Remove diagnostics tied to retired syntax, documentation excerpt matches,
fixed job counts and duplicate replays. Keep permission, scope, dependency
and exact certificate checks even when the final propositions agree.

The [core proof targets](../tests/language) consume fresh program inputs
from `target/alaya/books/`. Cargo supplies the active modules and Lake
tracks each input separately. A change to the inequality chain checks
`Steps` without recompiling induction. The extended experiments continue
to use temporary directories. The independent statements and dependency
audits remain in the corresponding Lean files.
