import Alaya.Language.Metatheory.Elaboration.Congruence

/-! Place source reasons in an equality before elaborating any evidence.
The input to the placement question is a fixed type compatibility test,
independent of whether the supplied proof checks. -/
namespace Alaya.Language.Congruence.Placement
open Alaya

variable {P : Type}

/-- A rigid reason has independently synthesized endpoints. A directed
reason needs an expected equality. Neither can be reordered or omitted. -/
structure Test (P : Type) where
  fits : P → Raw → Raw → Bool
  rigid : P → Bool

abbrev Path (P : Type) := Tree P × List P

def direct (test : Test P) (x y : Raw) : List P → List (Path P)
  | [] => []
  | h :: rest => if test.fits h x y then [(.given ⟨x, y, h⟩, rest)] else []

def descend (test : Test P) (x y : Raw) : List P → Bool
  | [] => false
  | h :: _ => !(test.rigid h && test.fits h x y)

/-- Enumerate positions in function-before-argument order. The Rust
implementation coalesces prefixes that consume the same number of
reasons. This reference keeps the individual paths for specification. -/
def paths (test : Test P) (x y : Raw) (input : List P) : List (Path P) :=
  if x = y then [(.same x, input)]
  else direct test x y input ++
    (if descend test x y input then
      match x, y with
      | .app f a, .app g b =>
        (paths test f g input).flatMap fun (l, rest) =>
          (paths test a b rest).map fun (r, last) => (.app l r, last)
      | _, _ => []
    else [])
termination_by structural x

inductive Fits (test : Test P) : Raw → Raw → List P → Tree P → List P → Prop
  | same (x input) : Fits test x x input (.same x) input
  | given {x y h rest} (changed : x ≠ y) (matchHead : test.fits h x y = true) :
      Fits test x y (h :: rest) (.given ⟨x, y, h⟩) rest
  | app {f a g b input l mid r rest} (changed : Raw.app f a ≠ Raw.app g b)
      (down : descend test (.app f a) (.app g b) input = true)
      (fn : Fits test f g input l mid) (arg : Fits test a b mid r rest) :
      Fits test (.app f a) (.app g b) input (.app l r) rest

variable {test : Test P} {x y : Raw} {input rest : List P} {tree : Tree P}

theorem Fits.member (fit : Fits test x y input tree rest) :
    (tree, rest) ∈ paths test x y input := by
  induction fit with
  | same => rw [paths.eq_def]; simp
  | given ne hit => rw [paths.eq_def, ite_eq_right ne]; exact List.mem_append_left _ (by simp [direct, hit])
  | @app f a g b xs l mid r last ne down _ _ left right =>
    rw [paths.eq_def, ite_eq_right ne]
    apply List.mem_append_right
    simp only [down, ↓reduceIte, List.mem_flatMap, List.mem_map]
    exact ⟨(l,mid), left, (r,last), right, rfl⟩

private theorem direct_fit (ne : x ≠ y) (ok : (tree,rest) ∈ direct test x y input) :
    Fits test x y input tree rest := by
  cases input with
  | nil => contradiction
  | cons h hs =>
    rw [direct] at ok
    split at ok
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp ok)
      exact .given ne ‹_›
    · contradiction

theorem fit_of_member {x y : Raw} {input rest : List P} {tree : Tree P}
    (member : (tree, rest) ∈ paths test x y input) :
    Fits test x y input tree rest := by
  rw [paths.eq_def] at member
  split at member
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp member)
    subst y
    exact .same _ _
  · rename_i ne
    rcases List.mem_append.mp member with h | h
    · exact direct_fit ne h
    split at h
    · rename_i down
      split at h
      · obtain ⟨⟨l, mid⟩, hl, ht⟩ := List.mem_flatMap.mp h
        obtain ⟨⟨r,last⟩, hr, eq⟩ := List.mem_map.mp ht
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        exact .app ne down (fit_of_member hl) (fit_of_member hr)
      · contradiction
    · contradiction
termination_by sizeOf x

theorem Fits.exact (fit : Fits test x y input tree rest) :
    tree.lhs = x ∧ tree.rhs = y ∧ tree.reasons.map Reason.evidence ++ rest = input := by
  induction fit with
  | same => exact ⟨rfl, rfl, rfl⟩
  | given => exact ⟨rfl, rfl, rfl⟩
  | app _ _ _ _ left right =>
    simp only [Tree.lhs, Tree.rhs, Tree.reasons, List.map_append, List.append_assoc,
      left.1, right.1, left.2.1, right.2.1, right.2.2, left.2.2, and_self]

def choices (test : Test P) (x y : Raw) (input : List P) : List (Tree P) :=
  if input.isEmpty then []
  else ((paths test x y input).filter fun p => p.2.isEmpty).map Prod.fst

theorem choices_iff : tree ∈ choices test x y input ↔
    input ≠ [] ∧ Fits test x y input tree [] := by
  by_cases e : input = []
  · simp [choices, e]
  simp only [choices, List.isEmpty_iff, e, ↓reduceIte, List.mem_map, List.mem_filter,
    ne_eq, not_false_eq_true, true_and]
  constructor
  · rintro ⟨⟨t, tail⟩, ⟨mem, rfl : tail = []⟩, rfl⟩
    exact fit_of_member mem
  · intro h
    exact ⟨(tree, []), ⟨h.member, rfl⟩, rfl⟩

/-- At a fixed position in the source list, a second layout cannot
be distinguished by examining later reasons. -/
inductive Count (α : Type) where
  | zero
  | one (x : α)
  | many

namespace Count
variable {α β : Type}

def ofList : List α → Count α
  | [] => .zero
  | [x] => .one x
  | _ => .many

def merge : Count α → Count α → Count α
  | .zero, r => r
  | l, .zero => l
  | _, _ => .many

theorem alternatives (xs ys : List α) :
    ofList (xs ++ ys) = merge (ofList xs) (ofList ys) := by
  match xs, ys with
  | [], _ | [_], [] | [_], [_] | [_], _ :: _ :: _
  | _ :: _ :: _, [] | _ :: _ :: _, [_] | _ :: _ :: _, _ :: _ :: _ => rfl

def product (combine : α → β → P) : Count α → Count β → Count P
  | .zero, _ | _, .zero => .zero
  | .one x, .one y => .one (combine x y)
  | _, _ => .many

/-- Compression commutes with continuing at the same remaining source
position. A suffix contributes no layouts, one layout or several. -/
theorem continueAt (combine : α → β → P) (xs : List α) (ys : List β) :
    ofList (xs.flatMap fun x => ys.map (combine x)) =
      product combine (ofList xs) (ofList ys) := by
  match xs, ys with
  | [], _ | [_], [] | [_], [_] | [_], _ :: _ :: _
  | _ :: _ :: _, [_] | _ :: _ :: _, _ :: _ :: _ => rfl
  | _ :: _ :: _, [] =>
    have h : ∀ zs : List α, zs.flatMap (fun _ => ([] : List P)) = [] := by
      intro zs
      induction zs with
      | nil => rfl
      | cons _ _ ih => exact ih
    simp only [List.map_nil, h]
    rfl

theorem unique {xs : List α} {a : α} : ofList xs = .one a ↔ xs = [a] := by
  match xs with
  | [] | [_] | _ :: _ :: _ => simp [ofList]

end Count

def select (test : Test P) (x y : Raw) (input : List P) : Count (Tree P) :=
  Count.ofList (choices test x y input)

theorem selected (ok : select test x y input = .one tree) :
    input ≠ [] ∧ Fits test x y input tree [] ∧
      ∀ other, Fits test x y input other [] → other = tree := by
  have eq : choices test x y input = [tree] := Count.unique.mp ok
  obtain ⟨nonempty, fit⟩ := choices_iff.mp (show tree ∈ choices test x y input by simp [eq])
  refine ⟨nonempty, fit, ?_⟩
  intro other h
  have mem := choices_iff.mpr ⟨nonempty, h⟩
  simpa only [eq, List.mem_singleton] using mem

theorem ambiguous {other : Tree P} (nonempty : input ≠ [])
    (first : Fits test x y input tree []) (second : Fits test x y input other [])
    (diff : tree ≠ other) :
    select test x y input = .many := by
  have h := choices_iff.mpr ⟨nonempty, first⟩
  have k := choices_iff.mpr ⟨nonempty, second⟩
  unfold select
  match eq : choices test x y input with
  | [] => rw [eq] at h; contradiction
  | [_] => rw [eq] at h k; exact (diff ((List.mem_singleton.mp h).trans (List.mem_singleton.mp k).symm)).elim
  | _ :: _ :: _ => rfl

private theorem bounded (t : Tree P) (r : Reason P) (mem : r ∈ t.reasons) :
    sizeOf r.lhs ≤ sizeOf t.lhs := by
  induction t with
  | same => contradiction
  | given h =>
    have eq : r = h := List.mem_singleton.mp mem
    subst r
    exact Nat.le_refl _
  | app f a ihf iha =>
    simp only [Tree.lhs, Raw.app.sizeOf_spec]
    rcases List.mem_append.mp mem with h | h
    · have := ihf h; omega
    · have := iha h; omega

private theorem no_reasons (t : Tree P) (empty : t.reasons = []) :
    t.lhs = t.rhs := by
  induction t with
  | same => rfl
  | given => contradiction
  | app _ _ hf ha =>
    obtain ⟨left,right⟩ := List.append_eq_nil_iff.mp empty
    rw [Tree.lhs, Tree.rhs, hf left, ha right]

private theorem smaller {f a : Tree P} (h : Reason P)
    (mem : h ∈ (Tree.app f a).reasons) : h.lhs ≠ (Tree.app f a).lhs := by
  intro eq
  have size : sizeOf h.lhs = 1 + sizeOf f.lhs + sizeOf a.lhs := by
    rw [eq, Tree.lhs, Raw.app.sizeOf_spec]
  rcases List.mem_append.mp mem with m | m
  · have := bounded f _ m; omega
  · have := bounded a _ m; omega

-- After placement the original reader must consume precisely these
-- typed reasons, even with more operands waiting for a sibling.
theorem Fits.reads (fit : Fits test x y input tree rest) (more : List (Reason P)) :
    ∃ portion, read x y (tree.reasons ++ more) = some portion ∧
      portion.tree = tree ∧ portion.rest = more := by
  induction fit generalizing more with
  | same =>
    rw [read.eq_def]
    simp [Tree.reasons]
  | given ne hit =>
    rw [read.eq_def]
    simp [ne, Tree.reasons]
  | @app f a g b xs l mid r last ne down fl fr ihl ihr =>
    obtain ⟨lf, left, ltree, lrest⟩ := ihl (r.reasons ++ more)
    obtain ⟨rf, right, rtree, rrest⟩ := ihr more
    have changed : (Tree.app l r).reasons ≠ [] := by
      intro empty
      have eq := no_reasons _ empty
      rw [Tree.lhs, Tree.rhs, fl.exact.1, fr.exact.1, fl.exact.2.1, fr.exact.2.1] at eq
      contradiction
    have nonempty : (Tree.app l r).reasons ++ more ≠ [] := by simp [changed]
    have diff : (((Tree.app l r).reasons ++ more).head nonempty).lhs ≠ Raw.app f a := by
      have h := smaller (f := l) (a := r) (((Tree.app l r).reasons ++ more).head nonempty)
        (by rw [List.head_append_of_ne_nil changed]; exact List.head_mem changed)
      rwa [Tree.lhs, fl.exact.1, fr.exact.1] at h
    rw [read.eq_def]
    simp only [ne, diff, false_and, ↓reduceDIte]
    rw [dite_eq_left nonempty]
    have consume : ∃ part, read f g ((Tree.app l r).reasons ++ more) = some part ∧
        part.tree = l ∧ part.rest = r.reasons ++ more := by
      rw [Tree.reasons, List.append_assoc]
      exact ⟨lf, left, ltree, lrest⟩
    obtain ⟨u, hu, ut, ur⟩ := consume
    have finish : ∃ part, read a b u.rest = some part ∧
        part.tree = r ∧ part.rest = more := by
      rw [ur]
      exact ⟨rf, right, rtree, rrest⟩
    obtain ⟨v, hv, vt, vr⟩ := finish
    simp [hu, hv, ut, vt, vr]

theorem unique_recovery (ok : select test x y input = .one tree) :
    recover x y tree.reasons = some tree ∧ tree.reasons.map Reason.evidence = input ∧
      ∀ other, Fits test x y input other [] → other = tree := by
  obtain ⟨nonempty, fit, only⟩ := selected ok
  have ids := fit.exact.2.2
  rw [List.append_nil] at ids
  have h : tree.reasons ≠ [] := fun e => nonempty (by rw [← ids, e]; rfl)
  have proof := fit.reads []
  rw [List.append_nil] at proof
  obtain ⟨part, readOk, shape, consumed⟩ := proof
  exact ⟨by simp [recover, h, readOk, consumed, shape], ids, only⟩

theorem denote {s : Signature} {n : Nat} {Γ : Ctx s n} {a : Ty s.types n}
    (I : Interpretation s) (η : TyEnv n) (ρ : Env I η Γ)
    (types : (s.types.map TypeDecl.id).Nodup) (consts : (s.consts.map Decl.id).Nodup)
    (u v : Term s n Γ a) (ok : select test u.erase v.erase input = .one tree)
    (facts : ∀ r ∈ tree.reasons, Holds I η ρ r) :
    Alaya.denote I η ρ u = Alaya.denote I η ρ v :=
  denote_eq I η ρ types consts u v _ (unique_recovery ok).1 facts

-- f a a = f b b. An untyped first reason could explain either
-- a = b or f a = f b. The last argument alone has no such choice.
private def call (t : Raw) := Raw.app (.app (.var 2) t) t
private def testPair : Test Bool where
  rigid := id
  fits fixed x y := !fixed || (x == .var 1 && y == .var 0)

theorem first_ambiguous :
    select testPair (call (.var 1)) (call (.var 0)) [false, true] = .many := by rfl

theorem second_unique :
    select testPair (call (.var 1)) (call (.var 0)) [true, false] =
      .one (.app (.app (.same (.var 2)) (.given ⟨.var 1, .var 0, true⟩))
        (.given ⟨.var 1, .var 0, false⟩)) := by rfl

run_meta Alaya.Language.audit [``Fits.member, ``fit_of_member, ``Fits.exact, ``choices_iff,
  ``Count.alternatives, ``Count.continueAt, ``Count.unique, ``selected, ``ambiguous,
  ``Fits.reads, ``unique_recovery, ``denote, ``first_ambiguous, ``second_unique]
#print axioms unique_recovery
#print axioms denote

end Alaya.Language.Congruence.Placement
