# Acceptance and test cleanup

Start with the smallest check that can catch the change. Run the full suite
for changes across the execution and public API boundary. Run the commands on this page from the repository root.

| Change | First local check | Failure to investigate |
| --- | --- | --- |
| [Models or trait methods](models.md) | `cargo alaya extract -p contracts --lib`, then `cargo alaya extract` for both provider choices | Unsupported projection, wrong instance or missing resource |
| Rust type or trait binding | [`cargo alaya verify compiler`](compiler.md) | Wrong concrete type, dispatch, arguments or return place |
| Runtime, MIR or visitor | `cargo alaya extract`, then `lake build Validation.Runtime.Correct TransformProof` | Source mismatch, move fault or failed refinement |
| Mathematical proof | `lake env python3 validation/scripts/books.py`, then the corresponding Lean root | The author's program or closed proof differs from the installed inputs |
| Borrowing | `python3 validation/scripts/borrowing.py` | The client changed across providers, or an execution or resource law failed |
| Cross-crate dependency | `cargo alaya verify links` | Stale evidence, public dependency, or return operand |
| Shared proof language | [Alaya's focused tests](../testing.md) | A pure inference, permission, replay or source-reading error |

## Default checks

The [workflow](../../.github/workflows/ci.yml) runs five independent jobs.
`cargo alaya verify` runs the same groups locally in sequence.

* `examples` discovers packages in [both example workspaces](../../examples)
  and requires verified functions or checked mathematical proofs on every
  selected target. The [runner](../../validation/scripts/examples.py) uses
  Cargo metadata and the public command. The [guide tests](../../validation/tests/guides.py)
  check runnable Rust snippets in a fresh workspace and compare partial
  proof bodies with their verified sources. The group also rebuilds the
  two separate source-linked ownership proofs.
* `proofs` checks the Alaya library and language, including exact source
  recovery and the independent proof checker. It also checks default Rust
  coverage, inline VCs, graph validation and loan mutations. The
  [inline theorem audit](../../tests/programs/Inline.lean) traces a
  release-mode Rust function to the CFG proof and Noel adequacy.
* `core` builds the Rust tools, checks the source and model projections, installs the
  runtime and borrowing theorems and checks fresh author input. It audits
  proof dependencies and axioms, tests missing and wrong providers and
  replays the simplifier, visitor composition and provider replacement.
  The same generic trait client runs under both borrowing configurations.
  [Loan controls](../../validation/tests/BorrowControls.lean) and the
  [polynomial](../../validation/proofs/replay/Polynomial.lean) are separate build
  targets. Importing `Svr` does not run them.
* `links` builds the linker, tests private and public changes in separate
  Cargo snapshots, and checks both clients with no provider in their
  import path. The final kernel proof connects both to the actual Rust
  provider and checks its selected by-value method. See the [link checks](cross-crate.md).
* `compiler` checks the [driver boundary](compiler.md) with real, isolated
  Rust mutations. These include a width swap invisible to the ghost model
  and a change of the runtime target behind an unchanged import alias.
  Independent changes to a resource, trait promise and ghost implementation
  must each fail. Selecting the library must work with a broken sibling
  exporter. A downstream workspace exercises Cargo selection and warm
  builds without Lean.

On a new checkout the focused commands use binaries from `core`. To prepare
just the proof tools, run `cargo build --locked -p alaya -p cargo-alaya -p expression-search` and
`lake build svr-proof`. After an intentional source change, regenerate the
review inputs with `lake env python3 validation/scripts/books.py --write` or
`lake env python3 validation/scripts/links.py --write` for the limits crates. Inspect the
diff and build the consuming theorem. CI never rewrites these inputs.

## What belongs in each group

Keep a direct positive example and a counterexample for each independent
claim. A true final proposition can mask an invalid intermediate step, a
wrong provider, an escaped witness or a different execution. Keep those
failures with the layer that can observe them. Check a failure's phase or
the relevant rule, avoiding complete diagnostic snapshots.

The pure grammar, source construction and library examples have moved to
Alaya. The retired syntax, counts of proof lines and jobs, document copies,
identical certificate encodings and repeated demonstrations have no gate
here. One closed implementation proof needs its program and canonical
text. A proof with holes also needs an independent verifier for each
proposed answer. Lake tracks external inputs at the modules that read
them, so changing a visitor fixture leaves borrowing proofs cached.

The [comparison group](../../validation/corpus) covers alternate presentations, the
tree schema and additional logical witness controls. Run it for changes
to those mechanisms with `cargo alaya verify comparison` or dispatch
the workflow with `extended` selected. Use [replay measurements](replay.md)
to study costs separately. Machine timings and historical reports do not
decide correctness.

When retiring a test, identify which incorrect implementation it catches.
If the same error is covered by a stronger check, remove the duplicate.
If the tested form is gone, keep any surviving invariant on current input.
Keep failures that expose different trust boundaries even if the examples
prove the same statement.
