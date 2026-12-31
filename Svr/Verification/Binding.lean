import Svr.Verification.Generate

/-! Reify a list of provider proofs. Both kinds of contract use the same
kernel check for lookup in the linked image and the space for child frames. -/
namespace Svr.Verification
open Lean Svr.Semantics Svr.Link

structure Target where
  image : Expr
  slot : Expr
  evidence : Expr

def linkedSlots (ty relation slots : Expr)
    (providers : List Target) : MetaM (Expr × Expr) := do
  let .succ u ← Meta.getLevel ty | throwError "expected a type of contracts"
  let mut linked := mkApp2 (mkConst ``Linked.nil [u]) ty relation
  let mut lib := []
  let mut targets := []
  for p in providers.reverse do
    linked := mkAppN (mkConst ``Linked.cons [u]) #[ty,relation,p.image,p.slot,
      ← Meta.mkListLit ty lib, ← Meta.mkListLit (mkConst ``Image) targets,p.evidence,linked]
    lib := p.slot :: lib
    targets := p.image :: targets
  unless ← Meta.isDefEq slots (← Meta.mkListLit ty lib) do
    throwError "a provider does not meet the imported operation contract"
  let images ← Meta.mkListLit (mkConst ``Image) targets
  return (images,linked)

def bindSlots (base : Name) (ty relation image slots : Expr)
    (providers : List Target) : MetaM (Expr × Expr) := do
  let .succ u ← Meta.getLevel ty | throwError "expected a type of contracts"
  let (images,linked) ← linkedSlots ty relation slots providers
  let capacity ← Meta.mkLe (mkApp (mkConst ``importsCost) images)
    (mkApp (mkConst ``Image.reserve) image)
  let bound ← proveChecked (base ++ `binding)
    (mkApp5 (mkConst ``SlotBinding [u]) ty relation image slots images)
    (mkAppN (mkConst ``SlotBinding.mk [u]) #[ty,relation,image,slots,images,
      ← Meta.mkEqRefl (← Meta.mkSome (← Meta.inferType images) images),linked,← Meta.mkDecideProof capacity])
  return (images,bound)

end Svr.Verification
