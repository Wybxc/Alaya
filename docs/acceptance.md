# Research gates

The verifier chooses the program, target, environment, allowed dependencies and required
proof roots. A search cache can suggest evidence only. A rejection test must observe
the expected diagnostic from that stage. Compilation errors, crashes and timeouts fail
the test. Audit kernel dependencies against propext, Classical.choice and Quot.sound.

## Implementation milestones

1. **M2.** Extract the Rust function used by the producer into an explicit execution
   semantics. State representation, machine bounds and frontend assumptions. Prove all
   normal returns preserve evaluation under every environment. Reify new goals, check
   the claimed computation and actually apply this theorem. Replay saved evidence without
   search. Reject a changed result, an equivalent uncomputed result, changed code, a
   different goal and missing theorem. Measure input size, bytes and independent replay
   time against ordinary rewrite derivations for the same targets.
2. **M3.** Prove the first-field and maximum contracts for escaping references. Track
   names, exclusive ownership, reborrows, delayed observations, resolution and returns.
   Prove the checked increment client using the interface. Switch to raw pointers under
   a specified memory semantics, keeping the client proof fixed. Exercise invalid fields,
   invalid pointer authority, early observation, overflow and duplicate return.
3. **M4.** Distribute a public specification, theorem and strategy in a library crate.
   Verify a client from its public interface. Compare search after changing a private
   implementation and a public contract. Recheck stale evidence with current dependencies,
   including forced cache hits and incompatible interpretation changes.

## Proof programming milestones

P1 gives logical contracts a weakest precondition and execution meaning. P2 admits
covered elimination and decreasing recursive calls. P3 fixes scoped obligations before
solvers run, with a checked root for each required step. P4 exposes them in readable Rust.
The acceptance corpus includes reversal, a filter bound, evaluation after substitution,
existential composition and a typed lambda calculus. Mutations target omitted assertions,
incorrect branches, witness escape, recursion and dependency cycles.

A logical value returned by a proof contract is an existential witness. Every possible
witness satisfying the postcondition must support the continuation. A runtime result
needs a separate execution judgment. A resourceful continuation receives only resources
transferred to it and the preserved frame. Only pure facts may be freely copied.
