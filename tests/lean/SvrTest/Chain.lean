import Svr.Verification.Assertions.Certify
import Svr.Logic.Places.Box
import Svr.Semantics.Run
import Alaya.BI.Basis

/-! Independently state the abstract predicate once for two physically
different implementations. Neither uses the emitted proof declarations. -/
namespace ChainChecks
open Noel Svr.Semantics Svr.Rust Svr.Logic Svr.Logic.Spatial Svr.VC
open scoped Noel.Logic

def nodes {A : Type} (b : BI A) (atIndex : Int → Int → A) (n h : Int) (xs : List Int) : A :=
  Alaya.Collections.recurse Int (BI A → (Int → Int → A) → Int → Int → A)
    (fun B _ _ p => Alaya.BI.emptyFact B (p = 0))
    (fun i _ rest B link len p =>
      Alaya.BI.sep B (Alaya.BI.emptyFact B (p = i))
        (Alaya.BI.sep B (Alaya.BI.emptyFact B (0 < p))
          (Alaya.BI.sep B (Alaya.BI.emptyFact B (p < len))
            (Alaya.BI.existsOf B fun q => Alaya.BI.sep B (link p q) (rest B link len q)))))
    xs b atIndex n h

def links (xs ys : List Int) : Resource.Contract := fun _ b =>
  let atNext := CellPath.member 0 (.address true)
  let limit := (ScalarType.address false).hi + 1
  ⟨fun cell seed => nodes b (cell atNext) limit (seed 0) xs,
   fun cell _ out => nodes b (cell atNext) limit (out 0) ys⟩

abbrev Chain (X : Type) := List (HeapAddress × X)
def keys {X} (xs : Chain X) := xs.map fun x => x.1.key

section Payloads
variable [Model] (T : SemanticType SpatialProp) (ty : RustType)
  (shape : ty.scalars = T.shape) (size offset : Nat)

/-- The payload may itself own data and need a destructor. An exclusive
allocation ticket prevents a second owner, even for an empty payload. -/
def asset (x : HeapAddress × T.Refinement) : SpatialProp :=
  Memory.allocation resources x.1.id x.1.base size .heap ∗ₙ
    (TypedPlace.ofAddress (T := T) (x.1.loc.shift offset) ty shape).owns x.2

def assets (xs : Chain T.Refinement) : SpatialProp :=
  xs.foldr (fun x rest => asset T ty shape size offset x ∗ₙ rest) Connectives.emp

theorem perm {xs ys : Chain T.Refinement} (h : xs.Perm ys) :
    assets T ty shape size offset xs = assets T ty shape size offset ys := by
  unfold assets
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons,ih]
  | swap x y l =>
    simp only [List.foldr_cons]
    rw [← BI.sep_assoc.to_eq,
      (BI.sep_comm (P := asset T ty shape size offset y) (Q := asset T ty shape size offset x)).to_eq,
      BI.sep_assoc.to_eq]
  | trans _ _ ih ij => exact ih.trans ij

def owned (i : Image) (n : Nat) (xs ys : Chain T.Refinement) : FunctionSpec :=
  let s := (links (keys xs) (keys ys) SpatialProp inferInstance).spec i.body.cfg.signature n
  { s with pre := fun a => s.pre a ∗ₙ assets T ty shape size offset xs
           post := fun a r => s.post a r ∗ₙ assets T ty shape size offset ys }

/-- Transport both the allocation and the *same* payload refinement for
each key, independently of the ordering of the links. -/
theorem preserve {i : Image} {xs ys : Chain T.Refinement} (order : xs.Perm ys)
    (verified : Svr.Verification.Assertions.Realizes i (links (keys xs) (keys ys)))
    {n} (enough : i.cost ≤ n) :
    Satisfies i (owned T ty shape size offset i n xs ys) .total := by
  unfold owned
  rw [← perm T ty shape size offset order]
  exact (verified n enough).frame (fun _ => assets T ty shape size offset xs)
end Payloads

private def slots (p : Radium.Loc) : Fields :=
  [⟨p,.address true⟩,⟨p.shift 8,⟨⟨8,8⟩,false,.integer⟩⟩]

/-- Three distinct allocations. Insert one additional allocation outside
the chain. Read back links as indices only after checking provenance. -/
def execute (image : Image) (empty := false) : Option (Nat × List Nat × List Int) := do
  let (a,h) ← Radium.Heap.empty.reserve .heap ⟨16,3⟩
  let (z,h) ← h.reserve .heap ⟨16,3⟩
  let (b,h) ← h.reserve .heap ⟨16,3⟩
  let (c,h) ← h.reserve .heap ⟨16,3⟩
  let key := Radium.Handle.observe
  let keys := [0,key a,key b,key c,key z]
  let fs := slots a ++ slots b ++ slots c ++ slots z
  let t ← storeFields h fs [key b,44,key c,55,0,66,key b,77]
  let (.returned r,u) := image.runIn 1000 t [] (ofFields [if empty then 0 else key a])
    | none
  guard ((List.range 4).all fun id => u.active id == h.active id)
  let [x,i,y,j,w,k,v,l] ← loadFields u fs | none
  return (keys.idxOf (r 0), [x,y,w,v].map keys.idxOf, [i,j,k,l])

def stale (image : Image) : Bool := Id.run do
  let some (p,h) := Radium.Heap.empty.reserve .heap ⟨16,3⟩ | return false
  let some t := h.free .heap p ⟨16,3⟩ | return false
  let some (q,h) := t.reserve .heap ⟨16,3⟩ | return false
  let some t := storeFields h (slots q) [0,33] | return false
  return q.addr == p.addr && (image.runIn 1000 t [] (ofFields [Radium.Handle.observe p])).1 == .fault

end ChainChecks
