# Publish a logic library

The [search tree](../examples/search-tree) is a separate Cargo workspace
and a separate Lake project. Start in the Alaya checkout.

```sh
(cd examples/search-tree/client && cargo alaya --no-search)
cargo alaya build --manifest-path examples/search-tree/Cargo.toml --workspace --no-search
```

The first command checks the client from an empty target directory, including
its proof dependencies. The second checks and publishes both packages.
The [provider](../examples/search-tree/src/lib.rs)
uses structural induction to show that inserting an integer keeps a tree
ordered within inclusive lower and upper bounds. It allows duplicates and
inserts an equal key on the left. Its helper `singleton` is private.
The [client](../examples/search-tree/client/src/lib.rs) uses the exported
theorem twice and uses a separate exported predicate in another statement.
Its executable `scale_key` rescales two bounds and an interior key.
The exported `scale_bounds` lemma proves that the key stays between
the new bounds. From this fact and the preconditions, the program
checker proves all three products fit in an `i32`. The integer lemma lives
in `keys`. A program importing just this module has no dependency on
the larger tree induction certificate in `order`.

Within an existing interpretation, mark a mathematical definition
`#[logic] pub fn` in the proof module to export it. This works for
ordinary propositions and for an assertion with an abstract BI
parameter. The importer receives the checked equation and can use
it in [a proof](language.md#local-definitions-and-methods) or in a
[program contract](programs/predicates.md). A private abbreviation
does not introduce a name for importers.

## Choose an interpretation

Ordinary proofs use Alaya's standard interpretation without any metadata.
To introduce another mathematical type, add a Lake dependency on `svr`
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
4. Import `Svr.Verify` and expose a typed entry point. Set
   `supportInterpreter = true` on the Lean executable so it can run
   the program checker's tactics.

```lean
def main := Svr.Verify.library TreeOrder.basis #[`TreeOrder]
```

To enable method notation, name a constant `Sort.method` and put the
receiver first. Here `Bst.insert` takes a tree and an integer. Both
`t.insert(x).ordered(lo, hi)` and `Bst::ordered(Bst::insert(t, x), lo, hi)`
refer to the same native interpretation. The [client](../examples/search-tree/client/src/lib.rs)
can call `t.insert(x).insert(y)` without registering another parser.

The array names the compiled Lean modules needed by the kernel. For several
profiles in one project, use [`Svr.Verify.libraries`](../examples/laws/lean/Laws/Main.lean).
The package profile checks the program and every proof it uses. A host
dedicated to mathematical modules can use `Alaya.Language.Cli.library`
without interpreter support.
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
with the same driver. `without` only removes rules.

## Choose a solver

The [limits example](../examples/limits) uses the standard solver. Its
[integration test](../tests/integration/limits/verify.py) stages a second
workspace with proofs that request `#[by(enclose)]`. The test adds a
[solver package](../tests/integration/limits/solver) to that workspace and
selects a binary in the provider's Cargo manifest.

```toml
[package.metadata.alaya.logic]
solver = { package = "limit-tools", bin = "limits-export" }
```

A string value selects a binary of the current package with the same
features. A separate package uses its own default features. The driver
passes `solve <requests.json>` to the binary and reads evidence from stdout.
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
[dependencies]
search-tree = { path = ".." }

[package.metadata.alaya.logic]
lake = ".."
checker = "tree-proof"
imports.order = { crate = "search_tree" }
```

When a crate is used only by proof modules, Cargo can report an unused
dependency because the logical calls are inside a macro. Add
`use search_tree as _;` outside the proof module to mark that dependency
as intentional.

For nested providers add `module = "verification::limits"` to the inline
table. To consume a file from another workspace, use a manifest-relative
path instead, for example `imports.order = "../artifacts/order.json"`.
Use `[package.metadata.alaya.logic.modules.client.imports]` to limit an
import to one Rust module.

A named import uses the active Cargo workspace graph. Selecting just the
client follows the current provider sources, including transitive imports.
A proof disabled by `cfg` or broken by an edit fails even if an old archive
exists. A file import selects that snapshot explicitly. Both forms undergo
the same checks in Lean.

`check` publishes nothing. `build` publishes just the selected roots after
all checks pass. To publish a provider as well, select its package or use
`--workspace`. A failed verification leaves the last successful artifacts
in place.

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
explicit evidence for the selected proofs. An implicit workspace dependency
can reuse solver answers from a prior build only when the entire reconstructed
archive matches after removing those answers. Lean rechecks that evidence
just as it does for a file import.

## Apply an exported theorem to a Rust function

A mathematical theorem supplies one fact to a program proof. A program
still needs an execution proof for its actual body. The [pure program
checker](programs/pure.md#use-a-proved-lemma) performs both checks with
the project's interpretation. In `scale_key`, rustc resolves
`#[using(search_tree::keys::scale_bounds(lo, x, hi, k))]` through the
ordinary Cargo dependency. The same mechanism selects
`search_tree::within` in the program's precondition and postcondition.
The contract carries the predicate definition and the separate theorem
in `keys`. Only the proof module calling `order::insert_ordered` needs
the `imports.order` entry.

The program artifact includes the proof archive for independent replay.
In a Lean file beside `TreeOrder.lean`, use the same basis to obtain
the executable's correctness theorem.

```lean
import TreeOrder
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
run_cmd Svr.Verification.checkFile TreeOrder.basis "target/alaya/contracts/tree_client/lib.json"
#check checked.«tree_client::scale_key».implements
```

For programs that transfer resources, see [the SVR execution check](programs/cross-crate.md).
