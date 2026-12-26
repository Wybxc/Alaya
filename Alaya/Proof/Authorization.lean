import Alaya.Proof.Acceptance

/-! Provenance of direct rule lookups. The validator first restricts
the catalog to an explicit list and then loads the native arguments.
Both passes preserve the rule stored at every participating key. -/
namespace Alaya.Proof.Acceptance
open Lean

-- Used only to reason about the TreeMap traversal as a list.
private theorem lawfulMeta : LawfulMonad MetaM :=
  LawfulMonad.mk' MetaM
    (by
      intro α x
      funext a b c d w
      change EST.bind (x a b c d) (fun v => pure (id v)) w = x a b c d w
      unfold EST.bind
      cases x a b c d w <;> rfl)
    (by intros; rfl)
    (by
      intro α β γ x f g
      funext a b c d w
      change EST.bind (EST.bind (x a b c d) (fun v => f v a b c d))
        (fun v => g v a b c d) w = EST.bind (x a b c d) _ w
      unfold EST.bind
      cases x a b c d w <;> rfl)

variable {s : Session} {w w' : World} {table : RuleTable} {rules : RuleArguments}
    {id : Alaya.Id} {rule : Rule} {proof : Lean.Expr}

theorem loaded_lookup (h : Runs s (loadRules table) w rules w')
    (used : rules[id]? = some (rule,proof)) : table[id]? = some rule := by
  letI := lawfulMeta
  unfold loadRules at h
  rw [Std.TreeMap.forIn_eq_forIn_toList] at h
  apply Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp
  generalize table.toList = items at h ⊢
  suffices ∀ start : RuleArguments, Runs s
      (forIn items start fun (key, r) acc => do
        let info ← getConstInfo r.theoremName
        let value := mkConst info.name (info.levelParams.map fun _ => Level.zero)
        return .yield (acc.insert key (r,value))) w rules w' →
      (id,rule) ∈ items ∨ start[id]? = some (rule,proof) by
    simpa using this ∅ h
  clear h
  induction items generalizing w with
  | nil =>
    intro start h
    rw [List.forIn_nil] at h
    exact .inr (by rw [(pure_ok h).1]; exact used)
  | cons item rest ih =>
    obtain ⟨key, r⟩ := item
    intro start h
    rw [List.forIn_cons] at h
    obtain ⟨out, u, step, tail⟩ := bind_ok h
    obtain ⟨info, v, _, done⟩ := bind_ok step
    obtain ⟨rfl, rfl⟩ := pure_ok done
    rcases ih _ tail with mem | hit
    · exact .inl (.tail _ mem)
    · simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq] at hit
      split at hit
      · subst key
        cases hit
        exact .inl (.head _)
      · exact .inr hit

variable {env : Alaya.Proof.Environment} {allow : List Alaya.Id}

private theorem select_lookup {idx : IdIndex Rule.id env.rules}
    {pick : Alaya.Id → RuleTable → Except String (ForInStep RuleTable)}
    (step : ∀ key acc res, pick key acc = .ok res →
      ∃ r, idx.table[key]? = some r ∧ res = .yield (acc.insert key r))
    {start : RuleTable} (ok : forIn allow start pick = .ok table)
    (hit : table[id]? = some rule) :
    (id ∈ allow ∧ rule ∈ env.rules ∧ rule.id = id) ∨ start[id]? = some rule := by
  induction allow generalizing start with
  | nil =>
    rw [List.forIn_nil] at ok
    cases ok
    exact .inr hit
  | cons key rest ih =>
    rw [List.forIn_cons] at ok
    cases e : pick key start with
    | error _ => rw [e] at ok; contradiction
    | ok res =>
      rw [e] at ok
      obtain ⟨r, lookup, rfl⟩ := step key start res e
      rcases ih (start := start.insert key r) ok with ⟨mem, found⟩ | prev
      · exact .inl ⟨.tail _ mem, found⟩
      · simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq] at prev
        split at prev
        · subst key
          cases prev
          exact .inl ⟨.head _, (idx.spec id _).mp lookup⟩
        · exact .inr prev

theorem authorized_lookup (h : env.authorize allow = .ok table)
    (hit : table[id]? = some rule) :
    id ∈ allow ∧ rule ∈ env.rules ∧ rule.id = id := by
  unfold Environment.authorize at h
  split at h
  · rename_i idx _
    dsimp only at h
    generalize loop : (forIn allow (∅ : RuleTable) _ : Except String RuleTable) = result at h
    cases result with
    | error => contradiction
    | ok table' =>
      cases h
      have origin := select_lookup (idx := idx) (by
        intro key acc res success
        split at success
        · contradiction
        · split at success
          · cases success
            exact ⟨_, by assumption, rfl⟩
          · contradiction) loop hit
      simpa using origin
  · contradiction

end Alaya.Proof.Acceptance
