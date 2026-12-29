import Svr.Verification.Certify

namespace Svr.Verification
open Lean Alaya Svr.Semantics Svr.Link Svr.Logic Svr.Spec

structure Provider where
  api : API
  image : Expr
  provides : Expr

/-- Actual providers must realize exactly the public slots used to build
the client certificate. Identity is checked on the linked images themselves. -/
def linkClient (base : Name) (identity : String) (ids : List String)
    (client : Certified) (providers : List Provider) : MetaM Provider := do
  let mut linked := mkConst ``Linked.nil
  let mut lib := []
  let mut targets := []
  for p in providers.reverse do
    linked := mkAppN (mkConst ``Linked.cons) #[p.image, p.api.spec,
      ← Meta.mkListLit (mkConst ``PublicSpec) lib, ← Meta.mkListLit (mkConst ``Image) targets,
      p.provides, linked]
    lib := p.api.spec :: lib
    targets := p.image :: targets
  let images ← Meta.mkListLit (mkConst ``Image) targets
  let slots := toExpr ids
  let bound ← proveChecked (base ++ `binding)
    (mkApp3 (mkConst ``Svr.Link.Binding) slots client.lib images)
    (mkApp5 (mkConst ``Svr.Link.Binding.mk) slots client.lib images (← Meta.mkEqRefl slots) linked)
  let id := toExpr identity
  let image ← defineChecked (base ++ `image) (mkApp3 (mkConst ``Image.link) id client.body images)
  let applied := mkAppN (mkConst ``CFGCorrect.bind)
    #[client.body, client.lib, client.api.spec, client.cfg, id, slots, images, bound,
      ← Meta.mkDecideProof (mkApp (mkConst ``Svr.Logic.Memory.Enough) image)]
  let provides ← proveChecked (base ++ `provides)
    (mkApp2 (mkConst ``Provides) image (mkConst (base ++ `spec))) (← Meta.mkAppM ``And.left #[applied])
  Language.audit [provides.constName!]
  return ⟨client.api, image, provides⟩

end Svr.Verification
