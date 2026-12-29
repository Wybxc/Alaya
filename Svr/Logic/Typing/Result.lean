import Svr.Logic.Typing.Placement

/-! Public observations can name a lent field by ordinal. The executable
return carries native pointer fragments. These certificates relate the
two without using a scalar observation to choose a physical continuation. -/
namespace Svr.Logic.Memory
open Svr.Semantics Svr.Rust

/-- The first leaf need not be at byte offset zero. -/
def Names (sg : Signature) (xs : Fields) (key : Int) (v : Option Radium.Value) : Prop :=
  ∃ (i : Nat) (x : Field) (p : Radium.Loc) (leaf : RustType.Leaf),
    key = (i : Int) ∧ xs[i]? = some x ∧ (i ∈ sg.projections ∧
      (sg.projections = [i] ∨ 0 < x.type.layout.size)) ∧
    sg.result.target.leaves.head? = some leaf ∧ x.loc = p.shift leaf.offset ∧ v = some (Radium.pointerBytes p)

def ReturnsValue (sg : Signature) (xs : Fields) (r : Output) : Prop :=
  if sg.returnsRef then Names sg xs (r.observation 0) r.pointer
  else r.pointer = none

/-- The candidate control state and the mathematical observation must
refer to exactly the same native projection of this argument list. -/
def RegisterAt (b : Body) (sg : Signature) (ids : List Nat) (dst : Nat)
    (key : Int) (c : Control) : Prop :=
  0 ≤ key ∧ (∃ r ∈ c.registers, r.holder = dst) ∧
    ∀ r ∈ c.registers, r.holder = dst →
      RegisterFits b r ∧ (r.pointee b == some sg.result.target) = true ∧ ids[key.toNat]? = some r.base ∧
      key.toNat ∈ sg.projections ∧
      (b.fields[r.base]?.any fun x => sg.projections == [key.toNat] || 0 < x.layout.size) = true

instance (b sg ids dst key c) : Decidable (RegisterAt b sg ids dst key c) := by
  unfold RegisterAt
  infer_instance

def ReturnFits (b : Body) (c : Control) (xs : List Scalar) : Prop :=
  let sg := b.cfg.signature
  if sg.returnsRef then
    match xs with
    | .num key :: _ => RegisterAt b sg (List.range sg.ownedTypes.length) 0 key c
    | _ => False
  else True

instance (b c xs) : Decidable (ReturnFits b c xs) := by
  unfold ReturnFits
  dsimp only
  split
  · split <;> infer_instance
  · infer_instance

def DeliveryFits (b : Body) (sg : Signature) (d : Delivery) : Prop :=
  match d.resume with
  | .direct _ => sg.returnsRef = false
  | .pointer dst choices => sg.returnsRef = true ∧ d.result = [] ∧
    ∀ pair ∈ choices, RegisterAt b sg d.loans dst pair.1 pair.2.target

instance (b sg d) : Decidable (DeliveryFits b sg d) := by
  unfold DeliveryFits
  split <;> infer_instance

variable {b : Body} {f : Frame} {c : Control} {sg : Signature} {ids : List Nat} {xs : Fields}
  {dst : Nat} {key other : Int} {v w : Option Radium.Value} {h : Radium.Heap}

theorem Names.present (a : Names sg xs key v) : ∃ u, v = some u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,eq⟩ := a
  exact ⟨_,eq⟩

theorem Names.agree (a : Names sg xs key v) (b : Names sg xs key w) : v = w := by
  obtain ⟨i,x,p,leaf,eq,loc,_,hd,shift,rfl⟩ := a
  obtain ⟨j,y,q,l,e,atY,_,first,addr,rfl⟩ := b
  cases show j = i by omega
  cases Option.some.inj (hd.symm.trans first)
  cases Option.some.inj (loc.symm.trans atY)
  have same := shift.symm.trans addr
  have : p = q := by
    cases p; cases q
    simpa [Radium.Loc.shift] using same
  rw [this]

theorem Names.unique (a : Names sg xs key v) (b : Names sg xs other v)
    (ready : Ready h xs) : key = other := by
  obtain ⟨i,x,p,leaf,eq,loc,⟨ix,pos⟩,hd,shift,rfl⟩ := a
  obtain ⟨j,y,q,l,e,atY,⟨iy,size⟩,first,addr,same⟩ := b
  have samePtr : p = q := by
    change some (Radium.Byte.fragment p 7 :: _) = some (Radium.Byte.fragment q 7 :: _) at same
    exact (Radium.Byte.fragment.inj (List.cons.inj (Option.some.inj same)).1).1
  cases samePtr
  cases Option.some.inj (hd.symm.trans first)
  apply Decidable.byContradiction
  intro diff
  rcases pos with one | pos
  · simp [one] at iy
    omega
  rcases size with one | size
  · simp [one] at ix
    omega
  have sep := ready.indices (show i ≠ j by omega) loc atY
  have equal := shift.trans addr.symm
  simp [Apart,Field.region,Radium.Region.Apart,equal,Layout.physical] at sep
  omega

theorem RegisterAt.binding (check : RegisterAt b sg ids dst key c)
    (placed : Placed (frameObjects b) f.fields) (types : f.fields.map Field.type = b.fields)
    (sel : Selects f.fields ids xs) {r : Binding} (mem : r ∈ c.registers) (eq : r.holder = dst) :
    Names sg xs key (some ((f.pointer b r).getD [])) := by
  obtain ⟨fits,tag,idx,projection,positive⟩ := check.2.2 r mem eq
  obtain ⟨ty,p,kind,_,enc,_,layout⟩ := placed.pointer fits
  cases Option.some.inj (kind.symm.trans (beq_iff_eq.mp tag))
  rw [← types,List.getElem?_map] at positive
  cases atX : f.fields[r.base]? with
  | none => simp [atX] at positive
  | some x =>
    simp [atX] at positive
    have width : 0 < r.width := by
      unfold RegisterFits at fits
      rw [kind] at fits
      obtain ⟨len,projects⟩ := fits
      exact len.symm ▸ (placed.project projects).1
    have first := congrArg List.head? layout
    simp [List.head?_take,Nat.ne_of_gt width,atX,locateFields] at first
    cases hd : sg.result.target.leaves.head? with
    | none => simp [hd] at first
    | some leaf =>
      have hx : x = ⟨p.shift leaf.offset,leaf.type⟩ := by simpa [hd] using first
      refine ⟨key.toNat,x,p,leaf,(Int.toNat_of_nonneg check.1).symm,
        (sel.2 _ _ idx).symm.trans atX,⟨projection,positive⟩,hd,by rw [hx],by rw [enc]; rfl⟩

theorem RegisterAt.names (check : RegisterAt b sg ids dst key c)
    (placed : Placed (frameObjects b) f.fields) (types : f.fields.map Field.type = b.fields)
    (sel : Selects f.fields ids xs) :
    Names sg xs key (readRegister (f.pointers b c) dst) := by
  obtain ⟨r,mem,eq⟩ := check.2.1
  have found : (c.registers.find? (·.holder == dst)).isSome :=
    List.find?_isSome.mpr ⟨r,mem,by simp [eq]⟩
  obtain ⟨u,get⟩ := Option.isSome_iff_exists.mp found
  rw [readRegister,Frame.pointers,List.find?_map]
  simp only [Function.comp_def,get,Option.map_some]
  have held := List.find?_some get
  exact check.binding placed types sel (List.mem_of_find?_eq_some get) (beq_iff_eq.mp held)

theorem RegisterAt.receive_eq (check : RegisterAt b sg ids dst key c)
    (placed : Placed (frameObjects b) f.fields) (types : f.fields.map Field.type = b.fields)
    (sel : Selects f.fields ids xs) {u : Radium.Value} (actual : Names sg xs key (some u)) :
    receive dst u (f.pointers b) c = f.pointers b c := by
  rw [receive,Frame.pointers,List.map_map]
  refine List.map_congr_left ?_
  intro r mem
  simp only [Function.comp_apply]
  by_cases eq : r.holder = dst
  · have good := check.binding placed types sel mem eq
    simp [eq,Option.some.inj (actual.agree good)]
  · simp [eq]

theorem ReturnFits.output {a : List Scalar} (s : Values) (ok : ReturnFits b c a)
    (placed : Placed (frameObjects b) f.fields) (types : f.fields.map Field.type = b.fields)
    (sel : Selects f.fields (List.range b.cfg.signature.ownedTypes.length) xs) :
    ReturnsValue b.cfg.signature xs (Semantics.output b.cfg.signature (f.pointers b c) (values s a)) := by
  unfold ReturnFits at ok
  dsimp only at ok
  unfold ReturnsValue Semantics.output
  split
  · rename_i yes
    simp only [yes,ite_true] at ok
    split at ok
    · exact ok.names placed types sel
    · contradiction
  · rfl

end Svr.Logic.Memory

namespace Svr.Logic
open Svr.Semantics Svr.Rust Memory

/-- Case analysis for the pure VC. This lookup is not used by step. -/
def continuation (r : Values) : Resume → Option Edge
  | .direct e => some e
  | .pointer _ cases => Semantics.select (r 0) cases none

private theorem matched {b : Body} {f : Frame} {sg : Signature} {ids : List Nat} {xs : Fields}
    {dst : Nat} {key : Int} {v : Radium.Value} {h : Radium.Heap} {e : Edge}
    (placed : Placed (frameObjects b) f.fields) (types : f.fields.map Field.type = b.fields)
    (sel : Selects f.fields ids xs) (ready : Ready h xs) (actual : Names sg xs key (some v))
    {cases : List (Int × Edge)}
    (check : ∀ pair ∈ cases, RegisterAt b sg ids dst pair.1 pair.2.target)
    (choice : Semantics.select key cases none = some e) :
    matchPointer dst v (f.pointers b) cases = some e ∧
    receive dst v (f.pointers b) e.target = f.pointers b e.target := by
  induction cases with
  | nil => contradiction
  | cons pair rest ih =>
    obtain ⟨k,d⟩ := pair
    have here : RegisterAt b sg ids dst k d.target := check (k,d) (by simp)
    have identified := here.names placed types sel
    rw [Semantics.select] at choice
    split at choice
    · rename_i eq
      cases eq
      cases choice
      exact ⟨by simp [matchPointer,identified.agree actual],here.receive_eq placed types sel actual⟩
    · rename_i ne
      have diff : readRegister (f.pointers b d.target) dst ≠ some v :=
        fun eq => ne (actual.unique (eq ▸ identified) ready)
      simpa [matchPointer,diff] using ih (fun _ hx => check _ (List.mem_cons_of_mem _ hx)) choice

theorem Memory.DeliveryFits.deliver {b : Body} {f : Frame} {sg : Signature} {d : Delivery}
    {h : Radium.Heap} {xs : Fields} {e : Edge} {out : Output} (check : DeliveryFits b sg d)
    (placed : Placed (frameObjects b) f.fields) (types : f.fields.map Field.type = b.fields)
    (sel : Selects f.fields d.loans xs) (ready : Ready h xs) (actual : ReturnsValue sg xs out)
    (choice : continuation out.observation d.resume = some e) :
    ∃ next, d.resume.deliver out (f.pointers b) = some (e,next) ∧
      next e.target = f.pointers b e.target := by
  unfold DeliveryFits at check
  cases tag : d.resume with
  | direct edge =>
    rw [tag] at check choice
    cases choice
    have absent : out.pointer = none := by simpa [ReturnsValue,check] using actual
    exact ⟨_,by simp [Resume.deliver,absent],rfl⟩
  | pointer dst cases =>
    rw [tag] at check choice
    obtain ⟨yes,_,all⟩ := check
    simp only [ReturnsValue,yes,ite_true] at actual
    obtain ⟨v,get⟩ := actual.present
    rw [get] at actual
    obtain ⟨branch,same⟩ := matched placed types sel ready actual all choice
    exact ⟨_,by simp [Resume.deliver,get,branch],same⟩

end Svr.Logic
