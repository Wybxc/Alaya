import Svr.Semantics.Frame
import Svr.Logic.Memory.Allocation

/-! Separation of physical regions. Lists describe the fields visible in
one Rust place or a collection of disjoint places lent to a callee. -/
namespace Svr.Logic.Memory
open Svr.Semantics Svr.Rust

def Apart (x y : Field) := x.region.Apart y.region
def Disjoint (xs ys : Fields) := ∀ x ∈ xs, ∀ y ∈ ys, Apart x y

def Available (h : Radium.Heap) (x : Field) : Prop :=
  x.type.Representable ∧ ∃ v, At h x.region v

structure Ready (h : Radium.Heap) (xs : Fields) : Prop where
  valid : ∀ x ∈ xs, Available h x
  apart : xs.Pairwise Apart

/-- An arbitrary framed field keeps its exact bytes, even if uninitialized. -/
def Keeps (h t : Radium.Heap) (xs : Fields) : Prop :=
  ∀ {r v}, At h r v → (∀ x ∈ xs, x.region.Apart r) → At t r v

variable {h t u : Radium.Heap} {xs ys zs : Fields} {x y : Field} {v : Int}

theorem Disjoint.symm (d : Disjoint xs ys) : Disjoint ys xs :=
  fun y hy x hx => Radium.Region.Apart.symm (d x hx y hy)

@[simp] theorem disjoint_append : Disjoint (xs ++ ys) zs ↔ Disjoint xs zs ∧ Disjoint ys zs := by
  simp [Disjoint, or_imp, forall_and]

@[simp] theorem disjoint_append_right : Disjoint xs (ys ++ zs) ↔ Disjoint xs ys ∧ Disjoint xs zs := by
  simp [Disjoint, or_imp, forall_and]

theorem Ready.nil (h) : Ready h [] := ⟨by simp, .nil⟩

theorem ready_append : Ready h (xs ++ ys) ↔ Ready h xs ∧ Ready h ys ∧ Disjoint xs ys := by
  constructor
  · intro a
    obtain ⟨l,r,d⟩ := List.pairwise_append.mp a.apart
    exact ⟨⟨fun x hx => a.valid x (List.mem_append_left _ hx), l⟩,
      ⟨fun x hx => a.valid x (List.mem_append_right _ hx), r⟩, d⟩
  · rintro ⟨l,r,d⟩
    refine ⟨?_, List.pairwise_append.mpr ⟨l.apart,r.apart,d⟩⟩
    intro x hx
    exact (List.mem_append.mp hx).elim (l.valid x) (r.valid x)

theorem ready_cons : Ready h (x :: xs) ↔ Available h x ∧ Ready h xs ∧ ∀ y ∈ xs, Apart x y := by
  constructor
  · intro a
    obtain ⟨d,r⟩ := List.pairwise_cons.mp a.apart
    exact ⟨a.valid x (by simp), ⟨fun y hy => a.valid y (by simp [hy]),r⟩,d⟩
  · rintro ⟨l,r,d⟩
    exact ⟨by simpa using And.intro l r.valid, List.pairwise_cons.mpr ⟨d,r.apart⟩⟩

theorem Ready.native (a : Ready h xs) : Representable (xs.map Field.type) := by
  intro ty mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  exact (a.valid x hx).1

theorem Keeps.refl (h xs) : Keeps h h xs := fun a _ => a

theorem Keeps.weaken (k : Keeps h t xs) (inc : xs ⊆ ys) : Keeps h t ys :=
  fun p d => k p (fun x hx => d x (inc hx))

theorem Keeps.trans (k : Keeps h t xs) (l : Keeps t u ys) : Keeps h u (xs ++ ys) :=
  fun a d => l (k a fun x hx => d x (List.mem_append_left _ hx))
    (fun y hy => d y (List.mem_append_right _ hy))

theorem Keeps.available (k : Keeps h t xs) (d : ∀ y ∈ xs, Apart y x)
    (a : Available h x) : Available t x := by
  obtain ⟨repr,v,atX⟩ := a
  exact ⟨repr,v,k atX d⟩

theorem Keeps.ready (k : Keeps h t xs) (d : Disjoint xs ys) (a : Ready h ys) : Ready t ys :=
  ⟨fun y hy => k.available (fun x hx => d x hx y hy) (a.valid y hy), a.apart⟩

theorem Keeps.load (k : Keeps h t xs) (d : ∀ y ∈ xs, Apart y x) (a : Available h x) :
    x.load t = x.load h := by
  obtain ⟨v,atX⟩ := a.2
  simp [Field.load, (k atX d).read, atX.read]

/-- A call with an additional BI footprint may change unrelated bytes.
Only the caller's fixed fields outside the loan are needed on return. -/
def KeepsOn (h t : Radium.Heap) (visible lent : Fields) : Prop :=
  ∀ x ∈ visible, (∀ y ∈ lent, Apart y x) → Available h x →
    Available t x ∧ x.load t = x.load h

theorem Keeps.onFields (k : Keeps h t ys) : KeepsOn h t xs ys :=
  fun _ _ dis ok => ⟨k.available dis ok, k.load dis ok⟩

theorem Keeps.loads (k : Keeps h t xs) (d : Disjoint xs ys) (a : Ready h ys) :
    loadFields t ys = loadFields h ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨hd,tl,_⟩ := ready_cons.mp a
    have head := k.load (fun x hx => d x hx y (by simp)) hd
    have tail := ih (fun x hx z hz => d x hx z (by simp [hz])) tl
    unfold loadFields at *
    simp only [List.mapM_cons,head,tail]

theorem roundtrip {ty : ScalarType} (native : ty.Representable) (ok : ty.lo ≤ v ∧ v ≤ ty.hi) :
    (ty.encode v).length = ty.layout.size ∧ ty.decode (ty.encode v) = some v := by
  have shape := native.2.2.2
  by_cases pointer : ty.isAddress = true
  · rw [ite_eq_left pointer] at shape
    have lo := (native.encoded ok)
    simp [ScalarType.word,pointer,Radium.IntType.contains,Radium.IntType.min] at lo
    simp only [ScalarType.encode,ScalarType.decode,ScalarType.readBytes,pointer,ite_true,shape.1,
      Radium.Handle.roundtrip lo.1]
    exact ⟨rfl,by simp [guard,ok]⟩
  rw [ite_eq_right pointer] at shape
  rcases shape with width | ⟨empty,tag⟩
  · have pos : ty.layout.size ≠ 0 := by
      rw [width]
      exact Nat.ne_of_gt (Nat.pow_pos (by decide))
    have dec := (Radium.int_roundtrip (Radium.IntType.encode_ok (native.encoded ok))).2
    simp [ScalarType.encode,ScalarType.decode,ScalarType.readBytes,pointer,pos,dec,guard,ok,width.symm]
  · have z : v = 0 := by
      simp [ScalarType.lo, ScalarType.hi, tag] at ok
      omega
    subst v
    simp [ScalarType.decode,ScalarType.readBytes, ScalarType.encode,pointer,empty,guard,ok]

theorem store (a : Available h x) (ok : x.type.lo ≤ v ∧ v ≤ x.type.hi) :
    ∃ t, x.store h v = some t ∧ Available t x ∧ x.load t = some v ∧
      Keeps h t [x] ∧ Shape t = Shape h := by
  obtain ⟨native, _, atX⟩ := a
  obtain ⟨width,decode⟩ := roundtrip native ok
  obtain ⟨t,w,new,preserve,shape⟩ := atX.write width
  exact ⟨t, by simp [Field.store, guard, ok, w], ⟨native, _, new⟩,
    by simp [Field.load,new.read,decode], fun prior d => preserve (d x (by simp)) prior, shape⟩

theorem clear (a : Available h x) :
    ∃ t, x.clear h = some t ∧ Available t x ∧ Keeps h t [x] ∧ Shape t = Shape h := by
  obtain ⟨native,_,atX⟩ := a
  obtain ⟨t,w,new,preserve,shape⟩ := atX.write
    (u := List.replicate x.type.layout.size .poison) (by simp [Field.region,Layout.physical])
  exact ⟨t,w,⟨native,_,new⟩,fun prior d => preserve (d x (by simp)) prior, shape⟩

private theorem stepReady (a : Ready h (x :: xs)) (k : Keeps h t [x]) (ax : Available t x) :
    Ready t (x :: xs) := by
  obtain ⟨_, ready, apart⟩ := ready_cons.mp a
  have disj : Disjoint [x] xs := by simpa [Disjoint]
  exact ready_cons.mpr ⟨ax, k.ready disj ready, apart⟩

private theorem finishReady (a : Ready h (x :: xs)) (k : Keeps h t xs) (tail : Ready t xs) :
    Ready t (x :: xs) := by
  obtain ⟨ax, _, apart⟩ := ready_cons.mp a
  exact ready_cons.mpr ⟨k.available (fun y hy => (apart y hy).symm) ax,tail,apart⟩

theorem clearFields_rule (a : Ready h xs) :
    ∃ t, clearFields h xs = some t ∧ Ready t xs ∧ Keeps h t xs ∧ Shape t = Shape h := by
  induction xs generalizing h with
  | nil => exact ⟨h,rfl,a,Keeps.refl h [],rfl⟩
  | cons x xs ih =>
    obtain ⟨t, changed, ax, frame, shape⟩ := clear (a.valid x (by simp))
    have temp := stepReady a frame ax
    obtain ⟨u,done,tail,rest,after⟩ := ih (ready_cons.mp temp).2.1
    exact ⟨u,by simp [clearFields,changed,done],finishReady temp rest tail,
      frame.trans rest, after.trans shape⟩

theorem storeFields_rule {vs : List Int} (a : Ready h xs)
    (count : vs.length = xs.length)
    (ok : fits (ofFields vs) 0 (xs.map Field.type)) :
    ∃ t, storeFields h xs vs = some t ∧ Ready t xs ∧ loadFields t xs = some vs ∧
      Keeps h t xs ∧ Shape t = Shape h := by
  suffices general : ∀ (s : Values) (i : Nat), fits s i (xs.map Field.type) →
      ∃ t, storeFields h xs (snapshot s i xs.length) = some t ∧ Ready t xs ∧
        loadFields t xs = some (snapshot s i xs.length) ∧ Keeps h t xs ∧ Shape t = Shape h by
    have e := general (ofFields vs) 0 ok
    rw [← count,snapshot_fields] at e
    exact e
  clear vs count ok
  induction xs generalizing h with
  | nil => exact fun _ _ _ => ⟨h, rfl, a, rfl, Keeps.refl h [], rfl⟩
  | cons x xs ih =>
    intro s i valid
    obtain ⟨lo,hi,tail⟩ := valid
    obtain ⟨t,w,ax,read,frame,shape⟩ := store (v := s i) (a.valid x (by simp)) ⟨lo,hi⟩
    have temp := stepReady a frame ax
    obtain ⟨_,ready,apart⟩ := ready_cons.mp temp
    obtain ⟨u,ws,axs,reads,rest,after⟩ := ih ready s (i+1) tail
    have read' := (rest.load (fun y hy => (apart y hy).symm) ax).trans read
    have eq : snapshot s i (x :: xs).length = s i :: snapshot s (i+1) xs.length := by
      simp [snapshot,List.range'_succ]
    refine ⟨u,by rw [eq]; simp [storeFields,w,ws],finishReady temp rest axs,?_,frame.trans rest,
      after.trans shape⟩
    rw [eq]
    unfold loadFields at *
    simp [read',reads]

end Svr.Logic.Memory
