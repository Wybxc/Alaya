import Svr.Logic.Memory.Dynamic

/-! A buffer owns one allocation. Only the contiguous initialized prefix
has typed values. Arbitrary bytes can follow it, including poison or the
old contents of a popped element. Keeping the tail in the same region
preserves the right to deallocate without granting a typed read. -/
namespace Svr.Logic.Memory.Buffer
open Svr.Semantics Svr.Rust Radium

structure LayoutOf (x : HeapSlot) (ty : ScalarType) (capacity : Nat) : Prop where
  extent : x.layout = ty.layout.physical.array capacity
  scalar : ty.Representable
  stride : ty.layout.physical.wellFormed
  positive : 0 < ty.layout.size

def Fits (ty : ScalarType) (xs : List Int) := ∀ v ∈ xs, ty.lo ≤ v ∧ v ≤ ty.hi

def encode (ty : ScalarType) (xs : List Int) := xs.flatMap ty.encode

def Contents (ty : ScalarType) (xs : List Int) (bytes : Value) :=
  Fits ty xs ∧ ∃ spare : Value, bytes = encode ty xs ++ spare

variable {x : HeapSlot} {ty : ScalarType} {cap : Nat} {xs ys : List Int}
  {h t : Heap} {v head tail : Value} {a z : Int}

@[simp] theorem empty (ty : ScalarType) (v : Value) : Contents ty [] v :=
  ⟨by simp [Fits],v,rfl⟩

@[simp] theorem encode_append (ty : ScalarType) (xs ys : List Int) :
    encode ty (xs ++ ys) = encode ty xs ++ encode ty ys := List.flatMap_append

@[simp] theorem encode_cons (ty : ScalarType) (a : Int) (xs : List Int) :
    encode ty (a :: xs) = ty.encode a ++ encode ty xs := rfl

@[simp] theorem fits_append : Fits ty (xs ++ ys) ↔ Fits ty xs ∧ Fits ty ys := by
  constructor
  · intro ok
    exact ⟨fun z mem => ok z (List.mem_append_left _ mem),
      fun z mem => ok z (List.mem_append_right _ mem)⟩
  · rintro ⟨left,right⟩ z mem
    exact (List.mem_append.mp mem).elim (left z) (right z)

@[simp] theorem fits_cons : Fits ty (a :: xs) ↔ (ty.lo ≤ a ∧ a ≤ ty.hi) ∧ Fits ty xs := by
  simp [Fits]

theorem length (native : ty.Representable) (bounded : Fits ty xs) :
    (encode ty xs).length = xs.length * ty.layout.size := by
  induction xs with
  | nil => simp [encode]
  | cons a xs ih =>
    obtain ⟨first,rest⟩ := fits_cons.mp bounded
    simp [ih rest,(roundtrip native first).1,Nat.succ_mul,Nat.add_comm]

theorem Contents.forget (stored : Contents ty (xs ++ ys) v) : Contents ty xs v := by
  obtain ⟨fits,spare,rfl⟩ := stored
  exact ⟨(fits_append.mp fits).1,encode ty ys ++ spare,by simp⟩

theorem LayoutOf.size (l : LayoutOf x ty cap) : x.layout.size = cap * ty.layout.size := by
  rw [l.extent,Nat.mul_comm]; rfl

theorem Contents.bound (stored : Contents ty xs v) (l : LayoutOf x ty cap)
    (own : x.Owns h v) : xs.length ≤ cap := by
  obtain ⟨fits,spare,rfl⟩ := stored
  have width : (encode ty xs ++ spare).length = x.layout.size := own.bytes.size
  rw [List.length_append,length l.scalar fits,l.size] at width
  exact Nat.le_of_mul_le_mul_right (by omega : xs.length * ty.layout.size ≤ cap * ty.layout.size)
    l.positive

def slot (x : HeapSlot) (ty : ScalarType) (i : Nat) : Field :=
  ⟨x.loc.offset ty.layout.physical i,ty⟩

private theorem locate (l : LayoutOf x ty cap) (bounded : Fits ty xs) (old : Value)
    (width : old.length = ty.layout.size) (own : x.Owns h (encode ty xs ++ old ++ tail)) :
    At h (slot x ty xs.length).region old ∧
    (slot x ty xs.length).loc.addr = x.base + (encode ty xs).length := by
  have off : (slot x ty xs.length).loc = x.loc.shift (encode ty xs).length := by
    rw [length l.scalar bounded,Int.natCast_mul]; rfl
  have addr : (slot x ty xs.length).loc.addr = x.base + (encode ty xs).length :=
    by rw [off]; rfl
  refine ⟨⟨?_,width,x.id,x.base,.heap,encode ty xs,tail,rfl,addr,own.whole⟩,addr⟩
  change (slot x ty xs.length).loc.aligned ty.layout.physical = true
  rw [off]
  apply aligned_shift (p := x.loc) (l := x.layout) own.bytes.aligned
  · rw [length l.scalar bounded]
    exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero
      (by simpa [Radium.Layout.wellFormed,Svr.Rust.Layout.physical] using l.stride)) (Nat.dvd_mul_left _ _)
  · rw [l.extent]; exact Nat.dvd_refl _

theorem read (l : LayoutOf x ty cap) (own : x.Owns h v)
    (stored : Contents ty (xs ++ a :: ys) v) :
    (slot x ty xs.length).load h = some a ∧ (ty.lo ≤ a ∧ a ≤ ty.hi) := by
  obtain ⟨fits,spare,rfl⟩ := stored
  obtain ⟨left,more⟩ := fits_append.mp fits
  have ok := (fits_cons.mp more).1
  obtain ⟨width,decode⟩ := roundtrip l.scalar ok
  have here := (locate l left (ty.encode a) width (tail := encode ty ys ++ spare)
    (by simpa only [encode_append,encode_cons,List.append_assoc] using own)).1
  exact ⟨by simp only [Field.load,here.read]; exact decode,ok⟩

theorem readAt (l : LayoutOf x ty cap) (own : x.Owns h v)
    (stored : Contents ty xs v) {i : Nat} (hi : i < xs.length) :
    (slot x ty i).load h = some xs[i] := by
  have parts : Contents ty (xs.take i ++ xs[i] :: xs.drop (i + 1)) v := by
    rw [← List.drop_eq_getElem_cons hi,List.take_append_drop]
    exact stored
  have loaded := (read l own parts).1
  rw [List.length_take_of_le (Nat.le_of_lt hi)] at loaded
  exact loaded

/-- `ys` is the part at and after the write. The empty case initializes
one element in the spare capacity. A write beyond the prefix would leave
a hole and has no corresponding rule. -/
private theorem decompose (l : LayoutOf x ty cap) (own : x.Owns h v)
    (stored : Contents ty (xs ++ ys) v) (room : xs.length < cap) :
    ∃ old spare : Value, old.length = ty.layout.size ∧
      v = encode ty xs ++ old ++ (encode ty ys.tail ++ spare) := by
  obtain ⟨fits,spare,rfl⟩ := stored
  obtain ⟨left,right⟩ := fits_append.mp fits
  cases ys with
  | nil =>
    have width : (encode ty (xs ++ []) ++ spare).length = x.layout.size := own.bytes.size
    rw [List.append_nil,List.length_append,length l.scalar left,l.size] at width
    have le := Nat.mul_le_mul_right ty.layout.size room
    rw [Nat.succ_mul] at le
    refine ⟨spare.take ty.layout.size,spare.drop ty.layout.size,?_,?_⟩
    · simp only [List.length_take]; omega
    · simp [encode,List.append_assoc]
  | cons a ys =>
    exact ⟨ty.encode a,spare,(roundtrip l.scalar (fits_cons.mp right).1).1,
      by simp [List.append_assoc]⟩

theorem write (l : LayoutOf x ty cap) (own : x.Owns h v)
    (stored : Contents ty (xs ++ ys) v) (room : xs.length < cap)
    (ok : ty.lo ≤ z ∧ z ≤ ty.hi) :
    ∃ t w, (slot x ty xs.length).store h z = some t ∧ x.Owns t w ∧
      Contents ty (xs ++ z :: ys.tail) w ∧ Preserves h t x.region ∧ Shape t = Shape h := by
  obtain ⟨old,spare,width,rfl⟩ := decompose l own stored room
  obtain ⟨left,right⟩ := fits_append.mp stored.1
  have later : Fits ty ys.tail := by
    cases ys with
    | nil => exact right
    | cons a ys => exact (fits_cons.mp right).2
  obtain ⟨here,addr⟩ := locate l left old width own
  have len := (roundtrip l.scalar ok).1
  obtain ⟨t,step,block,keep,same⟩ := here.writeIn (u := ty.encode z) len
    (id := x.id) rfl addr own.whole
  have before : (encode ty xs ++ old ++ (encode ty ys.tail ++ spare)).length =
      x.layout.size := own.bytes.size
  have act := shape_active same
  refine ⟨t,encode ty xs ++ ty.encode z ++ (encode ty ys.tail ++ spare),
    ?_,⟨own.positive,?_,⟨own.bytes.aligned,?_,x.id,x.base,.heap,[],[],rfl,?_,?_⟩⟩,
    ⟨fits_append.mpr ⟨left,fits_cons.mpr ⟨ok,later⟩⟩,spare,?_⟩,?_,same⟩
  · change (slot x ty xs.length).region.write h (ty.encode z) = _ at step
    simp [Field.store,show (slot x ty xs.length).type = ty from rfl,guard,ok,step]
  · change t.active x.id = _
    rw [act]; exact own.ticket
  · change (encode ty xs ++ ty.encode z ++ (encode ty ys.tail ++ spare)).length = x.layout.size
    simpa only [List.length_append,width,len] using before
  · simp [HeapSlot.region,HeapSlot.loc]
  · simpa using block
  · simp [List.append_assoc]
  · intro r w apart live
    apply keep _ live
    rcases apart with tag | lo | hi
    · exact Or.inl tag
    · right; left
      change (slot x ty xs.length).loc.addr + (ty.layout.size : Int) ≤ _
      change x.base + (x.layout.size : Int) ≤ _ at lo
      rw [List.length_append,List.length_append,width] at before
      omega
    · right; right
      change _ ≤ (slot x ty xs.length).loc.addr
      change _ ≤ x.base at hi
      omega

def atKey (ty : ScalarType) (key capacity : Int) : HeapSlot :=
  ⟨(key / Handle.radix).toNat,key % Handle.radix,ty.layout.physical.array capacity.toNat⟩

/-- An allocation is nonempty, fits the Rust offset limit and denotes a
contiguous array of plain scalars. The bytes outside the prefix are owned
even though they are not known to be initialized. -/
structure Valid (ty : ScalarType) (key capacity : Int) : Prop where
  keyPos : 0 < key
  keyFits : key ≤ (ScalarType.address false).hi
  basePos : 0 < key % Handle.radix
  endFits : key % Handle.radix + ((capacity.toNat * ty.layout.size : Nat) : Int) < Handle.radix
  capacityPos : 0 < capacity
  limit : capacity.toNat * ty.layout.size < 2^63
  plain : ty.isAddress = false
  layout : LayoutOf (atKey ty key capacity) ty capacity.toNat

def payload (ty : ScalarType) (key capacity : Int) (xs : List Int) (v : Value) :=
  Valid ty key capacity ∧ Contents ty xs v

theorem Valid.location {key capacity : Int} (ok : Valid ty key capacity) :
    Handle.location key = (atKey ty key capacity).loc := by
  rw [Handle.location,ite_eq_right (Int.ne_of_gt ok.keyPos)]
  rfl

/-- Adding the byte offset cannot carry into the provenance half of the
observation. The resulting field has exactly the original allocation id. -/
theorem Valid.address {key capacity : Int} (ok : Valid ty key capacity)
    {i : Nat} (le : i ≤ capacity.toNat) :
    let q := key + (i : Int) * ty.layout.size
    Handle.location q = (slot (atKey ty key capacity) ty i).loc ∧
      ((ScalarType.address false).lo ≤ q ∧ q ≤ (ScalarType.address false).hi) := by
  have pos := ok.keyPos
  have bound := ok.keyFits
  have base := ok.basePos
  have small := ok.endFits
  have off := Nat.mul_le_mul_right ty.layout.size le
  let z := i * ty.layout.size
  have final : key % Handle.radix + (z : Int) < Handle.radix := by omega
  have fits : key + (z : Int) ≤ 340282366920938463463374607431768211455 := by
    change key ≤ 340282366920938463463374607431768211455 at bound
    unfold Handle.radix at final
    omega
  have width : (i : Int) * ty.layout.size = z := (Int.natCast_mul ..).symm
  dsimp only
  rw [width]
  refine ⟨?_,by change 1 ≤ _; omega,fits⟩
  have rep := Handle.observe_location (z := key) (Int.le_of_lt pos)
  rw [ok.location] at rep
  have id : Handle.observe ((slot (atKey ty key capacity) ty i).loc) = key + (z : Int) := by
    simp only [slot,HeapSlot.loc,Loc.offset,Loc.shift,Handle.observe] at rep ⊢
    rw [← Int.add_assoc,rep]
    exact congrArg (key + ·) width
  conv => lhs; arg 1; rw [← id]
  apply Handle.location_observe
  · change 0 < key % Handle.radix + (i : Int) * ty.layout.size
    rw [width]; omega
  · change key % Handle.radix + (i : Int) * ty.layout.size < Handle.radix
    rw [width]; exact final

theorem Valid.observe {key capacity : Int} (ok : Valid ty key capacity)
    {i : Nat} (le : i ≤ capacity.toNat) :
    Handle.observe (slot (atKey ty key capacity) ty i).loc = key + (i : Int) * ty.layout.size := by
  obtain ⟨loc,lo,_⟩ := ok.address le
  rw [← loc]
  apply Handle.observe_location
  change 1 ≤ _ at lo
  omega

end Svr.Logic.Memory.Buffer
