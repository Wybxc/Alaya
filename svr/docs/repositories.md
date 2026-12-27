# Repository layout decision

**Recommendation**  Develop Alaya and SVR in one Git repository, with
independent packages and acceptance targets. Keep Alaya at the root and
place SVR under `svr/`. This is an evaluated layout. Both live repositories
still use the [pinned dependency](migration.md).

The important coupling is a change to the meaning of a declaration.
An edit to binders, definitions or a public law often needs a matching
Rust consumer, Lean interpretation and counterexample. As of
[776e70d](https://github.com/Wybxc/self-verified-rust/commit/776e70d6863b7274d3777865fb7ff628c5627caa),
102 first-parent SVR snapshots used ten Alaya revisions. The sample covers
early development. It indicates coordination cost, with little evidence
about long-term release frequency. Each update currently crosses two
manifests, two lockfiles and a verifier for their agreement.

| Choice | Consequence |
| --- | --- |
| Separate repositories and a shared Alaya library | Independent releases and access controls. A cross-cutting change needs an Alaya commit before both resolvers can pin it. |
| One repository and separate Cargo and Lake roots | One review can change the producer, verifier and examples together. Pure clients keep the small Rust API. SVR can pin compiler internals and resource logic locally. |
| One crate or one mandatory build | Pure changes would inherit compiler and verification dependencies. The syntax can already be shared without this cost. |

## What the layout trial checked

A temporary tree used `../rust/alaya` for Cargo and `..` for Lake from
`svr/`. Cargo resolved the workspace offline, and the compiled selectors
produced the same three declarations. Lake built `Svr.Model.Selection`
against the local library. Alaya's proof protocol and focused specification
tests also built independently. No reverse Rust or Lean dependency was needed.

The staged client builds exposed one additional dependency. Copying only
the SVR workspace loses the relative Alaya path. Supplying just its `rust/`
directory still loses inherited workspace metadata. Staging the root Cargo
manifest alongside that directory restored the locked, offline build of
both limits crates with proof support. The same arrangement ran the
[compiler controls](compiler.md) in isolation.

## Migration order

1. Import the SVR history under `svr/` while preserving commit ancestry
   and attribution. Keep existing remotes and release references available.
2. Replace the two Git dependencies together. Regenerate both lockfiles.
   Replace the revision comparison with a check that Cargo and Lake use
   the intended local package. Update isolated snapshots to include the
   inherited workspace metadata.
3. Keep proof grammar and the pure checker in Alaya. Keep `rustc_driver`,
   Rust places, resources and executable return traces in SVR. See the
   [parser boundary](compiler.md).
4. Run Alaya's acceptance suite independently. Run the affected SVR
   groups for changes to shared definitions, syntax, kernel interfaces or
   proof data. Keep the heavy comparison corpus on demand.
5. Switch the default contribution location after both paths pass on a
   clean checkout. Moving issue trackers, permissions and releases remains
   a separate repository decision.
