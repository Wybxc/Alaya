import Svr.Verification.Certify

namespace Svr.Verification
open Lean Alaya Svr.Semantics Svr.Link Svr.Logic Svr.Spec Svr.Rust

structure Provider where
  api : API
  image : Expr
  provides : Expr

def definition (f : Instance) (client : Certified) : Expr :=
  mkApp3 (mkConst ``FunctionDef.mk) (toExpr f.key) client.body (toExpr f.targets)

def programName (ns : Name) := ns ++ `svrProgram

def defineProgram (ns : Name) (entries : List Expr) : MetaM Expr := do
  defineChecked (programName ns) (mkApp (mkConst ``Svr.Semantics.Program.mk)
    (← Meta.mkListLit (mkConst ``FunctionDef) entries))

/-- A caller may supply a stronger contract. The operation precondition
must suffice for the concrete call, and every actual result must meet the
promised postcondition, including the returned owner observations. -/
def Provider.asOperation (p : Provider) (promise : API) (base : Name) : Elab.Term.TermElabM Provider := do
  unless p.api.signature == promise.signature do throwError "incompatible operation signature"
  if p.api.description == promise.description then return p
  let goal := mkApp2 (mkConst ``Svr.Spec.Refines) p.api.spec promise.spec
  let defs := (← layoutFacts base [promise.signature]).map mkIdent
  let term ← `(by
    refine Svr.Spec.Refines.mk rfl ?_ ?_
    all_goals
      intros
      simp [$[$defs:ident],*, Svr.Spec.PublicSpec.contract, Svr.Spec.PublicSpec.withViews,
        Svr.Spec.PublicSpec.clauses, Svr.Spec.Formula.holds, Svr.Spec.allowedResult,
        Svr.Semantics.fits, Scalar.eval, Op.apply, bit, get_snapshot, data_list,
        read_list, List.range'_succ] at *
      <;> (repeat' first | apply And.intro | intro) <;> first | trivial | omega)
  let saved ← Elab.Term.saveState
  let refines ← try proveChecked (base ++ `refines) goal (← solve term goal) catch e =>
    let why ← e.toMessageData.toString
    saved.restore
    throwError "function does not satisfy the operation contract\n{why}"
  let proof ← Meta.mkAppM ``Provides.refine #[p.provides,refines]
  return ⟨promise,p.image,proof⟩

/-- Actual providers must realize exactly the public slots used to build
the client certificate. Identity is checked on the linked images themselves. -/
def linkClient (base : Name) (program entry : Expr)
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
  let image ← defineChecked (base ++ `image) (mkApp2 (mkConst ``Image.mk) program entry)
  let capacity ← Meta.mkLe (mkApp (mkConst ``importsCost) images)
    (mkApp (mkConst ``Image.reserve) image)
  let bound ← proveChecked (base ++ `binding)
    (mkApp3 (mkConst ``Svr.Link.Binding) image client.lib images)
    (mkAppN (mkConst ``Svr.Link.Binding.mk) #[image,client.lib,images,
      ← Meta.mkEqRefl (← Meta.mkSome (← Meta.inferType images) images),linked,← Meta.mkDecideProof capacity])
  let applied := mkAppN (mkConst ``CFGCorrect.bind)
    #[client.lib, client.body, client.api.spec, client.cfg, image, images,
      ← Meta.mkEqRefl client.body, bound,
      ← Meta.mkDecideProof (mkApp (mkConst ``Svr.Logic.Memory.Enough) image)]
  let provides ← proveChecked (base ++ `provides)
    (mkApp2 (mkConst ``Provides) image (mkConst (base ++ `spec))) (← Meta.mkAppM ``And.left #[applied])
  Language.audit [provides.constName!]
  return ⟨client.api, image, provides⟩

end Svr.Verification
