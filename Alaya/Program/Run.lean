import Alaya.Program.Pure

/-! Execute a closed, acyclic program directly. The machine receives
only executable functions. A separate invariant relates those functions
to the contracts the verifier used for modular reasoning. -/
namespace Alaya.Program.Pure

@[instance_reducible] private def fitsDec (s : Store) (i : Nat) (rs : List Range) : Decidable (fits s i rs) :=
  match rs with
  | [] => isTrue trivial
  | t :: ts =>
    have := fitsDec s (i + 1) ts
    show Decidable (t.lo ≤ s i ∧ s i ≤ t.hi ∧ fits s (i + 1) ts) from inferInstance

attribute [local instance] fitsDec

abbrev Machine := Nat → Store → Option Store

def Code.exec (machine : Machine) (s : Store) : Code → Option Store
  | .ret base => some (fun i => s (base + i))
  | .fail => none
  | .assign base types xs next =>
    let t := update s base xs.length (values s xs)
    if types.length = xs.length ∧ fits t base types then next.exec machine t else none
  | .guard p next => if p.eval s = 1 then next.exec machine s else none
  | .branch p yes no => if p.eval s = 1 then yes.exec machine s else no.exec machine s
  | .call target args base width next =>
    match machine target (values s args) with
    | none => none
    | some out => next.exec machine (update s base width out)

def Implements (c : Contract Store Store) (run : Store → Option Store) : Prop :=
  ∀ s, c.pre s → ∃ r, run s = some r ∧ c.post s r

structure Linked (lib : List Provider) where
  machine : Machine
  realizes : ∀ i f, lib[i]? = some f → Implements f.signature.contract (machine i)

variable {lib : List Provider}

theorem Code.exec_of_wp (link : Linked lib) (code : Code) (s : Store) (post : Store → Prop)
    (h : wp (code.denote lib s) post) :
    ∃ r, code.exec link.machine s = some r ∧ post r := by
  induction code generalizing s with
  | ret base => exact ⟨_, rfl, h⟩
  | fail => exact False.elim h
  | assign base types xs next ih =>
    rw [denote, wp_establish] at h
    rw [exec, ite_eq_left h.1]
    exact ih _ (h.2 h.1)
  | guard p next ih =>
    rw [denote, wp_establish] at h
    rw [exec, ite_eq_left h.1]
    exact ih _ (h.2 h.1)
  | branch p yes no left right =>
    rw [denote, wp_branch] at h
    by_cases test : p.eval s = 1
    · rw [exec, ite_eq_left test]
      exact left _ (h.1 test)
    · rw [exec, ite_eq_right test]
      exact right _ (h.2 test)
  | call target args base width next ih =>
    rw [denote] at h
    cases found : lib[target]? with
    | none =>
      rw [found] at h
      exact False.elim h
    | some f =>
      rw [found] at h
      have steps := (wp_establish ..).mp h
      have call := (wp_call ..).mp (steps.2 steps.1)
      obtain ⟨r, actual, spec⟩ := link.realizes _ _ found _ call.1
      rw [exec, actual]
      exact ih _ (call.2 r spec)

def Linked.empty : Linked [] :=
  ⟨fun _ _ => none, by simp⟩

def Function.run (f : Function) (link : Linked lib) (s : Store) : Option Store :=
  f.body.exec link.machine s

theorem Function.implements (f : Function) (link : Linked lib) (h : f.Correct lib) :
    Implements f.signature.contract (f.run link) :=
  fun s pre => Code.exec_of_wp _ _ _ _ (h s pre)

def Linked.add (link : Linked lib) (f : Function) (h : f.Correct lib) :
    Linked (lib ++ [⟨f.signature, f.valid lib h⟩]) where
  machine i := if i = lib.length then f.run link else link.machine i
  realizes := by
    intro i provider lookup
    by_cases old : i < lib.length
    · rw [List.getElem?_append_left old] at lookup
      rw [ite_eq_right (Nat.ne_of_lt old)]
      exact link.realizes _ _ lookup
    · rw [List.getElem?_append_right (Nat.le_of_not_lt old)] at lookup
      cases eq : i - lib.length with
      | zero =>
        have : i = lib.length := by omega
        rw [ite_eq_left this]
        simp [eq] at lookup
        subst provider
        exact f.implements link h
      | succ => simp [eq] at lookup

run_meta Alaya.Language.audit [``Code.exec_of_wp, ``Function.implements, ``Linked.add]

end Alaya.Program.Pure
