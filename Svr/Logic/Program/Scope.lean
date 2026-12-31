import Svr.Logic.Program.Correctness

/-! A scope records which unfoldings an open proof supports. A successful
physical step consumes one unfolding. Pure reasoning, resource updates and
composition preserve the current scope. The total stage is its own child,
so only a well-founded argument can discharge a total loop. -/
namespace Svr.Logic.Spatial
open Svr.Semantics.Boundary Svr.Spec Noel Jingle.Std
open scoped Noel.Logic

structure Scope where
  allows : Stage → Prop
  down : ∀ {s t}, allows s → Stage.Earlier t s → allows t

namespace Scope

instance : Membership Stage Scope := ⟨allows⟩
instance : LE Scope := ⟨fun A B => ∀ ⦃s⦄, s ∈ A → s ∈ B⟩

def full (mode : Correctness) : Scope where
  allows s := s = .total → mode = .total
  down := by
    intro s t ok h
    cases h with
    | total => exact ok
    | child => intro eq; contradiction

def prior (B : Scope) : Scope where
  allows t := ∃ s ∈ B, Stage.Earlier t s
  down := by
    rintro a b ⟨s,h,ha⟩ hb
    exact ⟨a,B.down h ha,hb⟩

variable {A B C : Scope}

theorem refl (B : Scope) : B ≤ B := fun _ h => h
theorem trans (h : A ≤ B) (k : B ≤ C) : A ≤ C := fun _ x => k (h x)
theorem earlier (B : Scope) : B.prior ≤ B := by
  rintro _ ⟨_,h,k⟩
  exact B.down h k

theorem restrict (h : A ≤ B) : A.prior ≤ B.prior := by
  rintro _ ⟨s,hs,k⟩
  exact ⟨s,h hs,k⟩

theorem covers {p r : Correctness} (h : p.covers r) : full r ≤ full p := by
  intro s ok
  change s = .total → r = .total at ok
  intro eq
  exact h.resolve_left (by rw [ok eq]; decide)

theorem maximal (B : Scope) : B ≤ full .total := fun _ _ _ => rfl

/-- Local hypotheses may only be used after at least one actual
instruction. The union premise holds for judgments checked pointwise
at all stages, including open statements with arbitrary continuations. -/
theorem coinduct (P : Scope → Prop) (safe : B ≤ full .partial)
    (union : ∀ C, C ≤ B → (∀ s ∈ C, ∃ D, s ∈ D ∧ D ≤ B ∧ P D) → P C)
    (step : ∀ C, C ≤ B → P C.prior → P C) : P B := by
  let good : Stage → Prop := fun s => ∃ D, s ∈ D ∧ D ≤ B ∧ P D
  have down : ∀ {s t}, good s → Stage.Earlier t s → good t := by
    rintro _ _ ⟨D,h,k,p⟩ earlier
    exact ⟨D,D.down h earlier,k,p⟩
  let C : Scope := {
    allows s := s ∈ B ∧ ∀ t, Stage.Earlier t s → good t
    down := fun {s t} h e => ⟨B.down h.1 e,fun _ => down (h.2 t e)⟩ }
  have sub : C ≤ B := fun _ h => h.1
  have ok : P C := by
    apply step C sub
    apply union _ (trans C.earlier sub)
    rintro t ⟨s,h,k⟩
    exact h.2 t k
  apply union B (refl _)
  intro s hs
  change good s
  cases s with
  | total => have impossible := safe hs rfl; contradiction
  | observe d =>
    induction d with
    | node f ih =>
      refine ⟨C,⟨hs,?_⟩,sub,ok⟩
      intro t e
      cases e with
      | child _ j => exact ih j (B.down hs (.child f j))

end Scope

namespace Stage
variable [Model] {P : SpatialProp} {E : CoPset} {e : Expr} {Q : Output → SpatialProp}

theorem close {mode : Correctness}
    (h : ∀ s ∈ Scope.full mode, P ⊢ₙ check s E e Q) :
    P ⊢ₙ programWP mode E e Q := by
  cases mode with
  | total => exact h .total (fun _ => rfl)
  | «partial» =>
    exact Depth.close ⟨E,e,Q⟩ fun d => h (.observe d) (by intro eq; contradiction)

theorem of_program {mode : Correctness} {s : Stage} (ok : s ∈ Scope.full mode) :
    programWP mode E e Q ⊢ₙ check s E e Q := by
  cases s with
  | total => rw [ok rfl]; exact Complete.refl
  | observe d =>
    exact Complete.trans (programWP.weaken (r := .partial) (.inl rfl) E e Q)
      (Depth.of_wp d ⟨E,e,Q⟩)

theorem of_total {s : Stage} :
    twp world E e Q ⊢ₙ check s E e Q :=
  of_program (mode := .total) (fun _ => rfl)

end Stage
end Svr.Logic.Spatial
