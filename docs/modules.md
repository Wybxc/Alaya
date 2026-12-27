# Publish a logic library

The [search tree](../examples/search-tree) is a separate Cargo workspace
and a separate Lake project. Start in the Alaya checkout.

```sh
cargo alaya build --manifest-path examples/search-tree/Cargo.toml --workspace --no-search
cargo alaya check --manifest-path examples/search-tree/client/Cargo.toml --no-search
```

The first command compiles two packages. The [provider](../examples/search-tree/src/lib.rs)
uses structural induction to show that inserting an integer keeps a tree
ordered within inclusive lower and upper bounds. It allows duplicates and
inserts an equal key on the left. Its helper `singleton` is private.
The [client](../examples/search-tree/client/src/lib.rs) uses the exported
theorem twice and uses a separate exported predicate in another statement.
The second command selects just the client. It replays the published provider
without invoking a solver or recompiling its proof from source.

## Choose an interpretation

Ordinary proofs use Alaya's standard interpretation without any metadata.
To introduce another mathematical type, add a Lake dependency on Alaya
and declare a Lean executable in [lakefile.toml](../examples/search-tree/lakefile.toml).
[TreeOrder.lean](../examples/search-tree/TreeOrder.lean) shows every step.

1. Define the native type, constants and theorems. Define a `TypeDecl` and
   extend a `TypeInterp` with the new type. Prove compatibility with the
   inherited model and lift its entries.
2. Give each mathematical constant a typed `Entry`, a native name and a
   denotation. Quote the native theorems you want to expose with `rule%`.
3. Declare the interpretation ID and available rules in a `Basis`.
   A `Family` describes an eliminator and the recursive fields of each
   constructor. A `Cover` describes the alternatives of a case rule.
4. Expose the same protocol as the standard checker with a typed entry point.

```lean
def main := Alaya.Language.Cli.library TreeOrder.basis #[`TreeOrder]
```

The array names the compiled Lean modules needed by the kernel. For several
profiles in one project, use [`Cli.libraries`](../svr/Checker/Proofs.lean).
The authority to load and run this executable comes from the local Cargo
project. Review its Lean code just as you would a build script.
The interface file cannot select the checker, Lean imports or any solver.

```toml
[package.metadata.alaya.logic]
checker = "tree-proof"
```

`lake` defaults to the directory containing this Cargo manifest. Set it
to a relative path if the Lake project lives elsewhere. A profile can
be selected for the whole package or for one active Rust module.

```toml
[package.metadata.alaya.logic.modules."transport::lambda"]
profile = "stlc"
without = ["Typing.cast_term", "Typing.cast_type", "Eq.trans"]
```

The [laws package](../examples/laws/Cargo.toml) uses several interpretations
with the same driver. `without` only removes rules. The [limits package](../examples/limits/Cargo.toml)
optionally names a Cargo binary as `solver`. The driver invokes that local
binary with `solve <requests.json>` and reads evidence from stdout.
The checker independently reconstructs the obligations. `--no-search` skips
the binary entirely.

## Link a proof

A public theorem is a `pub fn` in a proof module. Only those signatures
are imported. Declare mathematical functions with `#[alaya::logic]`
and list them in `definitions(...)` in dependency order. In the Cargo
driver, an unqualified definition belongs to the importing proof module.
To publish an explicit ID, qualify it with the module name, such as
`order.within`. The checker validates its body in the selected interpretation.

`cargo alaya build` stages a replayable JSON archive under
`<target-dir>/alaya/interfaces/<crate>/<Rust module path>.json`.
Each `::` in the path becomes a directory separator. The active target
and feature selection determine what is published. Select one configuration
per path. Use separate `--target-dir` values to retain different builds.

Declare the dependency in the consuming package. The key names the logical
module. Cargo uses the Rust crate name, with underscores.

```toml
[package.metadata.alaya.logic]
lake = ".."
checker = "tree-proof"
imports.order = { crate = "search_tree" }
```

For nested providers add `module = "verification::limits"` to the inline
table. To consume a file from another workspace, use a manifest-relative
path instead, for example `imports.order = "../artifacts/order.json"`.
Use `[package.metadata.alaya.logic.modules.client.imports]` to limit an
import to one Rust module.

When both targets are selected, `check` and `build` order them by their
logical dependencies and use the current provider. A failing provider
blocks its clients. Selecting just the client uses the previously built
archive. Rebuild the provider to pick up source changes. `check` leaves no
published files. `build` installs its outputs only after all checks pass.
A failed verification leaves the last successful artifacts in place.

## What survives the boundary?

An [archive](../Alaya/Language/Linking/Archive.lean) contains a topological list
of interfaces, typed proof programs, local restrictions and any submitted
evidence. Private proofs are replayable data and are visible in the file.
Only directly imported public laws enter the client's proof scope.
Transitive definitions remain available to interpret signatures.
The same dependency reached by two paths must have identical contents.

Lean validates each header against its actual book and the client's
interpretation. It replays every theorem, including private and unused ones,
then installs the verified exports under fresh kernel names. A matching
interpretation label alone proves nothing. No theorem name, successful
check flag or executable from the archive is trusted. `--no-search` requires
the current source to be explicit. Published dependencies can carry solver
evidence, which is checked again without running a solver.

These are mathematical interfaces. A theorem asserting that a value exists
does not prove that any Rust function returns it. A runtime provider also
needs a proof relating the program to that contract. See the
[separate execution check](programs/cross-crate.md).
