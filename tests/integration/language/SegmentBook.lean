import Alaya.Language.Checking.Module
import Alaya.BI.Basis
import Svr.DependencyAudit

/-! Pin the meaning of the downstream predicate independently of Rust's
elaborator. A weaker premise, a different cell or a fixed start is detectable. -/
namespace SegmentBook
open Noel Alaya.Language
open scoped Noel.Logic
set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

run_meta do
  let _ ← explicitBook {basis := Alaya.BI.profile}
    (include_str "segments.json") `SegmentBook.Checked

variable {X T A : Type} [b : Noel.BI A] (cell : X → T → X → A) (x y z : X) (xs ys : List T)

def seg : A :=
  Alaya.Collections.recurse T (Noel.BI A → (X → T → X → A) → X → X → A)
    (fun B _ p q => Alaya.BI.emptyFact B (p = q))
    (fun a _ rest B edge p q => Alaya.BI.existsOf B fun n =>
      Alaya.BI.sep B (edge p a n) (rest B edge n q)) xs b cell x y

theorem join : seg cell x y xs ∗ₙ seg cell y z ys ⊢ₙ seg cell x z (xs ++ ys) :=
  Checked.join_segments X T A b cell x y z xs ys

theorem cut : seg cell x z (xs ++ ys) ⊢ₙ
    Alaya.BI.existsOf b (fun m => seg cell x m xs ∗ₙ seg cell m z ys) :=
  Checked.cut_at X T A b cell x z xs ys

theorem focus : seg cell x z (xs ++ ys) ⊢ₙ
    Alaya.BI.existsOf b (fun m => seg cell m z ys ∗ₙ Alaya.BI.forAll b (fun ws =>
      seg cell m z ws -∗ₙ seg cell x z (xs ++ ws))) :=
  Checked.focus X T A b cell x z xs ys

run_meta do
  Svr.DependencyAudit.check [``focus]
    [``Checked.join_segments, ``Checked.cut_at, ``Alaya.Proof.Catalog.listInduction,
     ``Alaya.Proof.Catalog.recurseNil, ``Alaya.Proof.Catalog.recurseCons,
     ``Alaya.BI.ofEq, ``Alaya.BI.unpackWith, ``Alaya.BI.witness,
     ``Alaya.BI.emptyElim, ``Alaya.BI.emptyIntro, ``Alaya.BI.curryWand, ``Alaya.BI.mono] []
  Alaya.Language.audit [``join, ``cut, ``focus]

end SegmentBook
