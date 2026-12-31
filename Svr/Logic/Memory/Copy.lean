import Svr.Logic.Memory.Buffer
import Svr.Semantics.Radium.Copy
import Alaya.Language.Audit

namespace Svr.Logic.Memory.Buffer
open Svr.Semantics Svr.Rust Radium

variable {x : HeapSlot} {ty : ScalarType} {cap : Nat} {xs : List Int}
  {h : Heap} {v head tail : Value}

/-- The part up to `n` is a single aligned region. Its spare suffix
stays inside the allocation, out of reach of this operation. -/
def headRegion (x : HeapSlot) (ty : ScalarType) (n : Nat) : Region :=
  ⟨x.loc,ty.layout.physical.array n⟩

private theorem prefixAt (l : LayoutOf x ty cap) {n : Nat}
    (width : head.length = n * ty.layout.size)
    (own : x.Owns h (head ++ tail)) : At h (headRegion x ty n) head := by
  have aligned := own.bytes.aligned
  change x.loc.aligned x.layout = true at aligned
  rw [l.extent] at aligned
  refine ⟨aligned,?_,x.id,x.base,.heap,[],tail,rfl,?_,?_⟩
  · rw [width,Nat.mul_comm]; rfl
  · simp [headRegion,HeapSlot.loc]
  · exact own.whole

/-- Copy all initialized elements into another allocation without using
a value interpretation of the spare bytes on either side. -/
theorem copy {y : HeapSlot} {room : Nat} {w : Value}
    (src : LayoutOf x ty cap) (dst : LayoutOf y ty room)
    (input : x.Owns h v) (output : y.Owns h w)
    (stored : Contents ty xs v) (space : xs.length ≤ room) (ne : x.id ≠ y.id) :
    ∃ t u, Region.copy h x.loc y.loc ty.layout.physical xs.length = some t ∧
      y.Owns t u ∧ Contents ty xs u ∧ Preserves h t y.region ∧ Shape t = Shape h := by
  obtain ⟨fit,tail,rfl⟩ := stored
  have len := length src.scalar fit
  have read := (prefixAt src len input).read
  let n := xs.length * ty.layout.size
  have full : w.length = y.layout.size := output.bytes.size
  have le : n ≤ w.length := by
    rw [full,dst.size]
    exact Nat.mul_le_mul_right _ space
  let old := w.take n
  let rest := w.drop n
  have slice : old ++ rest = w := List.take_append_drop ..
  have width : old.length = n := by simp [old,Nat.min_eq_left le]
  have target : y.Owns h (old ++ rest) := slice.symm ▸ output
  have atDest := prefixAt dst width target
  have size : (encode ty xs).length = (headRegion y ty xs.length).layout.size := by
    rw [len,Nat.mul_comm]; rfl
  obtain ⟨t,write,block,keep,shape⟩ := atDest.writeIn size (id := y.id)
    (pre := []) (post := rest) rfl (by simp [headRegion,HeapSlot.loc]) target.whole
  have act := shape_active shape
  refine ⟨t,encode ty xs ++ rest,?_,⟨output.positive,?_,
    ⟨output.bytes.aligned,?_,y.id,y.base,.heap,[],[],rfl,?_,?_⟩⟩,
    ⟨fit,rest,rfl⟩,?_,shape⟩
  · have apart : x.loc.provenance ≠ y.loc.provenance := fun eq => ne (Provenance.alloc.inj eq)
    have distinct : (headRegion x ty xs.length).Apart (headRegion y ty xs.length) :=
      Or.inl apart
    unfold headRegion at read write distinct
    simp [Region.copy,guard,distinct,read,write]
  · change t.active y.id = _
    rw [act]; exact output.ticket
  · have whole : (old ++ rest).length = y.layout.size := target.bytes.size
    change (encode ty xs ++ rest).length = y.layout.size
    simpa only [List.length_append,len,width,n] using whole
  · simp [HeapSlot.region,HeapSlot.loc]
  · simpa using block
  · intro r z apart live
    apply keep _ live
    rcases apart with tag | lo | hi
    · exact Or.inl tag
    · refine Or.inr (Or.inl ?_)
      have short : (headRegion y ty xs.length).layout.size ≤ y.layout.size := by
        rw [← size,len]
        exact Nat.le_trans le (Nat.le_of_eq full)
      change y.base + ((headRegion y ty xs.length).layout.size : Int) ≤ _
      change y.base + (y.layout.size : Int) ≤ _ at lo
      omega
    · exact Or.inr (Or.inr hi)

run_meta Alaya.Language.audit [``copy]
end Svr.Logic.Memory.Buffer
