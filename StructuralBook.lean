import Svr.Proof.Module

/-! Standalone structural derivations with no search or previously
registered target. The private reverse-append helper is proved here. -/
namespace StructuralBook
open Svr.Proofs

set_option maxRecDepth 32768
set_option maxHeartbeats 40000000

run_meta do
  let result ← explicitBook {basis := Standard.profile}
    (include_str "proofs/structural/program.json") `StructuralBook.Checked
  unless result.exports.length == 2 do throwError "unexpected structural exports"

theorem append_assoc (A : Type) (xs ys zs : List A) :
    List.append (List.append xs ys) zs = List.append xs (List.append ys zs) :=
  Checked.append_assoc A xs ys zs

theorem reverse_append (A : Type) (xs ys : List A) :
    (List.append xs ys).reverse = List.append ys.reverse xs.reverse :=
  Checked.reverse_append A xs ys

theorem reverse_reverse (A : Type) (xs : List A) : xs.reverse.reverse = xs :=
  Checked.reverse_reverse A xs

run_meta Svr.audit [``append_assoc, ``reverse_append, ``reverse_reverse,
  ``Checked.append_assoc.accounted, ``Checked.reverse_append.accounted,
  ``Checked.reverse_reverse.accounted, ``Checked.reverse_reverse.complete]
#print axioms reverse_reverse
#print axioms Checked.reverse_reverse.accounted

end StructuralBook
