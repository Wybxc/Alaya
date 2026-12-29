import Svr.Rust.CFG

/-! Proof scripts and compiler facts are attached to instructions by
position. Coverage includes unreachable blocks and is independent of
the order of the submitted table. -/
namespace Svr.Spec.Sites
open Svr.Rust

def points (cfg : CFG) (accept : Statement → Bool) : List Point :=
  cfg.blocks.zipIdx.flatMap fun (b,i) =>
    b.statements.zipIdx.filterMap fun (s,j) => if accept s then some ⟨i,j⟩ else none

theorem mem_points {cfg : CFG} {accept : Statement → Bool} {p : Point} :
    p ∈ points cfg accept ↔ ∃ s, cfg.statementAt p = some s ∧ accept s = true := by
  constructor
  · intro found
    obtain ⟨⟨b,i⟩, block, rest⟩ := List.mem_flatMap.mp found
    obtain ⟨⟨s,j⟩, stmt, atPoint⟩ := List.mem_filterMap.mp rest
    simp only [List.mem_zipIdx_iff_getElem?] at block stmt
    change (if accept s then some (Point.mk i j) else none) = some p at atPoint
    split at atPoint
    · rename_i ok
      cases atPoint
      exact ⟨s, by simp [CFG.statementAt, block, stmt], ok⟩
    · contradiction
  · rintro ⟨s, found, ok⟩
    obtain ⟨b, block, stmt⟩ := Option.bind_eq_some_iff.mp found
    exact List.mem_flatMap.mpr ⟨(b,p.block), List.mem_zipIdx_iff_getElem?.mpr block,
      List.mem_filterMap.mpr ⟨(s,p.statement), List.mem_zipIdx_iff_getElem?.mpr stmt, by simp [ok]⟩⟩

def check (required supplied : List Point) (duplicate detached missing : String) :
    Except String Unit := do
  unless supplied.Nodup do throw duplicate
  unless ∀ p ∈ supplied, p ∈ required do throw detached
  unless ∀ p ∈ required, p ∈ supplied do throw missing

theorem coverage {required supplied : List Point} {duplicate detached missing : String}
    (ok : check required supplied duplicate detached missing = .ok ()) :
    supplied.Nodup ∧ ∀ p, p ∈ required ↔ p ∈ supplied := by
  simp only [check, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
  repeat' first | contradiction | split at ok
  refine ⟨by assumption, fun p => ⟨?_, ?_⟩⟩ <;> exact (by apply_assumption)

theorem lookup {α : Type} {table : List α} {key : α → Point} {p : Point}
    (unique : (table.map key).Nodup) (present : p ∈ table.map key) :
    ∃ entry, table.find? (fun x => key x == p) = some entry ∧ key entry = p ∧
      ∀ other ∈ table, key other = p → other = entry := by
  induction table with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at unique present
    by_cases here : key x = p
    · refine ⟨x, by simp [here], here, ?_⟩
      intro y mem eq
      rcases List.mem_cons.mp mem with rfl | tail
      · rfl
      · exact (unique.1 (List.mem_map.mpr ⟨y, tail, eq.trans here.symm⟩)).elim
    · obtain ⟨entry, found, eq, only⟩ := ih unique.2 (present.resolve_left (Ne.symm here))
      refine ⟨entry, by simp [here, found], eq, ?_⟩
      intro y mem same
      rcases List.mem_cons.mp mem with rfl | tail
      · contradiction
      · exact only y tail same

end Svr.Spec.Sites
