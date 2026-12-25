# Frozen scenarios

These inputs describe the proposed Rust surface. They are separate from Cargo targets.
Annotations, mathematical types, closure quantification, ownership snapshots, and
tactic syntax are experimental. Source locations and binder spellings may change
during lowering. Declaration identities and these judgments must survive.

| Entry | Independent goal and allowed evidence | Mutation and expected rejection |
|---|---|---|
| Arithmetic.double_even | ∀ n, even (2*n), by witness n and the definition. add_zero may use Nat.add_zero. | Fix the IR, emit 3*k. Correspondence fails at 2. |
| List.assoc / transform | ∀ A xs ys zs, (xs ++ ys) ++ zs = xs ++ (ys ++ zs). Reuse List.append_assoc or use only List induction and append equations in a separate proof. | map[Nat,Bool] with a Nat → Bool function and List Bool. Reject argument 2, expected List Nat. No assoc or alias in induction. |
| Simplifier.simplify | ∀ env, eval input env = eval output env by congruence and add-zero. | Report 0 for x+0. Reject the result, x = 1 refutes it. |
| Tactic.prove | Apply the registered assoc theorem to three Nat lists. | A valid True proof fails the fixed target comparison. |
| Borrow.increase_max | Under the upper bound, use only larger_mut's final-value contract to increase the maximum by one. | Selecting the lesser violates the contract. (1,2) becomes (2,2), maximum 2 instead of 3. |
