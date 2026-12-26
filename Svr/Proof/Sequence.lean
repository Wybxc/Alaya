import Svr.Proof.Program

/-! Bind a returned mathematical value. A return that skips the second
part of a sequence still passes its value to the external continuation. -/
namespace Svr.Script
open Alaya.Examples

variable {A B : Type}

/-- Replace fallthrough and return separately. In particular, plugging
the continuation into the final instruction alone would miss early exits. -/
def plug (b : Program A) (fallthrough : Program B) (k : A → Program B) : Program B :=
  match b with
  | .skip => fallthrough
  | .haveFact p => .seq (.haveFact p) fallthrough
  | .call p q h => .seq (.call p q h) fallthrough
  | .seq a b => plug a (plug b fallthrough k) k
  | .split p h a b => .split p h (plug a fallthrough k) (plug b fallthrough k)
  | .choose p branches => .choose p fun x => plug (branches x) fallthrough k
  | .ret x => k x

theorem plug_obligations (b : Program A) (fallthrough : Program B) (k : A → Program B)
    (P : Prop) (K : B → Prop) :
    Block.obligations (plug b fallthrough k) P K ↔
      Block.obligations b (Block.obligations fallthrough P K)
        (fun x => Block.obligations (k x) P K) := by
  induction b generalizing fallthrough with
  | skip | haveFact | call | ret => rfl
  | seq a b left right =>
    rw [plug, left, Block.obligations, propext (right fallthrough)]
  | split p h a b left right =>
    rw [plug, Block.obligations, Block.obligations, left, right]
  | choose p branches ih =>
    simp only [plug, Block.obligations, ih]

/-- Falling off a value-returning program fails its obligation even when
the continuation ignores that value. -/
def bind (b : Program A) (k : A → Program B) : Program B := plug b (.haveFact False) k

theorem wp_bind (b : Program A) (k : A → Program B) (K : B → Prop) :
    wp (bind b k) K ↔ wp b fun a => wp (k a) K := by
  unfold wp bind
  rw [plug_obligations]
  simp only [Block.obligations, false_implies, and_true]

theorem bad_fallthrough (k : A → Program B) (K : B → Prop) :
    ¬ wp (bind .skip k) K := fun h => (wp_bind .skip k K).mp h

theorem early_return (x : A) (k : A → Program B) (K : B → Prop) :
    wp (bind (.seq (.ret x) (.haveFact False)) k) K ↔ wp (k x) K :=
  wp_bind _ _ _

run_meta Svr.audit [``plug_obligations, ``wp_bind, ``bad_fallthrough, ``early_return]

end Svr.Script
