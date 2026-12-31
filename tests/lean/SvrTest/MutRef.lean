import Svr.Logic.MutRef.View

/-! Real addresses, including two disjoint bytes sharing one allocation. -/
namespace SvrTest.MutRef
open Svr.Semantics Svr.Semantics.Boundary Svr.Logic Svr.Logic.Spatial
open Noel Jingle.Std
open scoped Noel.Logic

private def ty : Svr.Rust.ScalarType := ⟨⟨1,1⟩,false,.integer⟩
private def left : Field := ⟨⟨.alloc 0,16⟩,ty⟩
private def right : Field := ⟨⟨.alloc 0,17⟩,ty⟩
private def data := ty.word.pack [41,22]
private def physical (bytes : Radium.Chunk) : Radium.Heap :=
  ⟨[⟨16,bytes.length,.stack,some bytes⟩]⟩

example : let h := physical data
    lang.step (.read right) h (.value ⟨ofFields [22],none⟩) h [] := Physical.read rfl

private theorem unreadable {c : Radium.Chunk} {field : Field}
    (bad : field.load (physical c) = none) : ¬lang.Reducible (.read field) (physical c) := by
  simp [read_iff,bad]

example : ¬lang.Reducible (.read right)
    (physical (data.set 1 ⟨.poison,.readers 0⟩)) := unreadable rfl

example : ¬lang.Reducible (.read right)
    (physical (data.set 1 ⟨.plain 22,.writer⟩)) := unreadable rfl

example : ¬lang.Reducible (.read ⟨⟨.alloc 1,17⟩,ty⟩) (physical data) := unreadable rfl
example : ¬lang.Reducible (.read ⟨⟨.alloc 0,18⟩,ty⟩) (physical data) := unreadable rfl

example : ¬lang.Reducible (.write right 88) ((physical data).close ⟨0,1⟩) := by
  rintro ⟨_,_,_,step⟩
  cases step with
  | write got => cases got

private theorem live : Memory.Ready (physical data) [left, right] := by
  have a : Memory.At (physical data) left.region [.plain 41] :=
    ⟨rfl,rfl,0,16,.stack,[],[.plain 22],rfl,rfl,rfl⟩
  have b : Memory.At (physical data) right.region [.plain 22] :=
    ⟨rfl,rfl,0,16,.stack,[.plain 41],[],rfl,rfl,rfl⟩
  exact Memory.ready_cons.mpr ⟨⟨by decide,_,a⟩,
    Memory.ready_cons.mpr ⟨⟨by decide,_,b⟩,Memory.Ready.nil _,by simp⟩,
    by simpa using (show Memory.Apart left right from .inr (.inl (by decide)))⟩

/-- A non-vacuous initial state, with a separation point inside the block. -/
theorem boot [Model] :
    ∃ r, ((Vault.model resources).pool ⊤ ∗ₙ world.state (physical data) ∗ₙ
      space 1024 ∗ₙ Memory.field resources left 41 ∗ₙ Memory.field resources right 22).holds r := by
  have ok : Memory.Piece.Valid (physical data)
      (.bundle (Memory.Room · 1024) [left,right] [41,22]) :=
    Memory.Piece.valid_bundle.mpr ⟨by unfold Memory.Room; decide,live,rfl⟩
  have proof := inhabit ok Memory.Piece.client
  simp only [Memory.Piece.bundle,Memory.Piece.fields,Memory.Piece.join_unit,
    ← Memory.owns_join] at proof
  exact proof

theorem preserve [Model] (n : Nat) (E : CoPset) :
    (space n ∗ₙ Memory.field resources right 22) ∗ₙ Memory.field resources left 41 ⊢ₙ
      twp world E (.write right 77) (fun r =>
        (Connectives.pure (Svr.Semantics.Values.get r.observation 0 = 77) ∗ₙ
          space n ∗ₙ Memory.field resources right 77) ∗ₙ Memory.field resources left 41) :=
  Complete.trans (BI.sep_mono_left (write 77 (by decide))) (twp_frame world _)

theorem no_duplicate [Model] (v z : Int) :
    Memory.field resources right v ∗ₙ Memory.field resources right z ⊢ₙ Connectives.pure False :=
  Complete.trans (Memory.separate _ _) (BI.pure_mono (fun h =>
    (show ¬right.region.Apart right.region by simp [Radium.Region.Apart]; decide) h))

run_meta Alaya.Language.audit [``boot, ``preserve, ``no_duplicate, ``SelectedField.location,
  ``SelectedField.modifyRelease, ``read_iff, ``LifetimeLogic.Borrow.reborrow]

end SvrTest.MutRef
