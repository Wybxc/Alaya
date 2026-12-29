import Bench.Workloads
import Lean.Util.Path

/-! Run `lake exe proofBench`. The first cycle is a warmup. All measured
kernel calls add a theorem to a fresh copy of the same kernel environment.
No proof search, module import, printing or dataset construction is timed. -/

open Lean Alaya.Proof
namespace ProofBench

private def yes := mkConst ``Bool.true
private def no := mkConst ``Bool.false
private def goal (batch : Expr) := mkApp2 (mkConst ``Batch.goal) batch (mkBVar 0)
private def binder (body : Expr) := mkLambda `x .default (mkConst ``Nat) body


/-- Data and the expression representing it are shared by all strategies. -/
private inductive Data where
  | leaf (term nativeGoal : Expr) (i : Nat) (forward before after : Bool)
  | pair (term nativeGoal : Expr) (count : Nat) (left right : Data)

private def Data.term : Data → Expr
  | .leaf t .. | .pair t .. => t

private def Data.target (d : Data) (native : Bool) : Expr :=
  if native then
    match d with
    | .leaf _ g .. | .pair _ g .. => g
  else goal d.term

private def makeData (first n : Nat) : Data :=
  if _h : n ≤ 1 then
    let f := first % 2 == 0
    let (l,r) := if f then (yes,no) else (no,yes)
    let value := mkApp2 (mkConst ``Nat.add) (mkBVar 0) (mkNatLit first)
    let padded := mkApp2 (mkConst ``Nat.add) (mkNatLit 0) value
    let (a,b) := if f then (padded,value) else (value,padded)
    let nativeGoal := mkApp3 (mkConst ``Eq [.one]) (mkConst ``Nat) a b
    .leaf (mkApp4 (mkConst ``Batch.leaf) (mkNatLit first) l l r) nativeGoal first f f (!f)
  else
    let l := makeData first (n/2)
    let r := makeData (first+n/2) (n-n/2)
    let nativeGoal := mkApp2 (mkConst ``And) (l.target true) (r.target true)
    .pair (mkApp2 (mkConst ``Batch.pair) l.term r.term) nativeGoal n l r
termination_by n
decreasing_by all_goals omega

private def reflectProof (t : Expr) :=
  let h := mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) yes
  mkApp3 (mkConst ``Batch.sound) t (mkBVar 0) h

/-- chunk = 0 emits every step. Larger chunks delegate whole subtrees to
the proved reflected checker, and join the results by conjunction. -/
private def proveBatch (native : Bool) (chunk : Nat) : Data → Except String Expr
  | .leaf t _ i forward before after => do
    if chunk > 0 then return reflectProof t
    unless before == forward && after == !forward do throw "bad endpoints"
    let value := mkApp2 (mkConst ``Nat.add) (mkBVar 0) (mkNatLit i)
    let proof := mkApp (mkConst ``Nat.zero_add) value
    if forward then return proof
    return mkApp4 (mkConst ``Eq.symm [.one]) (mkConst ``Nat)
      (mkApp2 (mkConst ``Nat.add) (mkNatLit 0) value) value proof
  | .pair t _ n l r => do
    if n ≤ chunk then return reflectProof t
    return mkApp4 (mkConst ``And.intro) (l.target native) (r.target native)
      (← proveBatch native chunk l) (← proveBatch native chunk r)

private def check (d : Declaration) : MetaM Nat := do
  let env := (← getEnv).toKernelEnv
  let options ← getOptions
  let start ← IO.monoNanosNow
  match env.addDecl options d with
  | .error _ => throwError "kernel rejected a benchmark proof"
  | .ok _ => return ((← IO.monoNanosNow) - start) / 1000

private def measureBatch (data : Data) (trial n chunk : Nat) (native : Bool) : MetaM Unit := Core.withCurrHeartbeats do
  let method := if chunk == 0 then "generated" else if chunk == n then "reflected" else "hybrid32"
  let label := if native then "native_" ++ method else "ir_" ++ method
  let type := mkForall `x .default (mkConst ``Nat) (data.target native)
  let start ← IO.monoNanosNow
  let .ok p := proveBatch native chunk data | throwError "failed to compile a batch"
  let d := Declaration.thmDecl {name := `measured,levelParams := [],type,value := binder p}
  let elapsed := ((← IO.monoNanosNow) - start)/1000
  let kernel ← check d
  IO.println s!"{label},{trial},{n},{n},0,0,{elapsed},{kernel}"

private def measure (label : String) (input : Input) (trial n : Nat)
    (env := Catalog.standard) : MetaM Unit := Core.withCurrHeartbeats do
  let bytes := (Protocol.encodeCertificate input.cert).compress
  let start ← IO.monoNanosNow
  let .ok json := Json.parse bytes | throwError "invalid benchmark JSON"
  let .ok proposal := Protocol.decodeCertificate json | throwError "benchmark decoding failed"
  let decoded ← IO.monoNanosNow
  let candidate ← Alaya.Proof.candidate env input.claim proposal
  let compiled ← IO.monoNanosNow
  match candidate with
  | .error e => throwError "{label}: {repr e}"
  | .ok d =>
    let kernel ← check d
    let prepareUs := (compiled-decoded)/1000
    IO.println s!"{label},{trial},{n},{proposal.steps.size},{bytes.utf8ByteSize},{(decoded-start)/1000},{prepareUs},{kernel}"

def bench (trials maxSize : Nat) : MetaM Unit := do
  IO.println "workload,trial,size,steps,certificate_bytes,decode_us,prepare_us,kernel_us"
  for trial in [:trials+1] do
    for n in [100,1000,10000] do
      if n > maxSize then continue
      let data := makeData 0 n
      for chunk in [n,0,32] do
        measureBatch data trial n chunk false
        measureBatch data trial n chunk true
      measure "rewrites" (rewrites n) trial n
      measure "sharing" (sharing n) trial n
      measure "polymorphic" (polymorphic n) trial n
      measure "registry" registry trial n (world n)
    for n in [8,32,64,128] do
      if n ≤ maxSize then measure "binders" (binders n) trial n

/-- Export production workloads for independent CLI replay. -/
def exportFiles (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for (name, input) in [("rewrites",rewrites 10000), ("sharing",sharing 10000),
      ("polymorphic",polymorphic 10000), ("binders",binders 128)] do
    IO.FS.writeFile (dir / (name ++ ".claim.json")) (Protocol.encodeClaim input.claim).compress
    IO.FS.writeFile (dir / (name ++ ".proof.json")) (Protocol.encodeCertificate input.cert).compress

end ProofBench

def main (args : List String) : IO Unit := do
  if let ["export",dir] := args then return ← ProofBench.exportFiles dir
  let trials := ((args[0]?.bind String.toNat?).getD 3)
  let maxSize := ((args[1]?.bind String.toNat?).getD 10000)
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Bench.Workloads}] {}
  let core : Core.Context := {fileName := "<bench>", fileMap := default, maxRecDepth := 65536}
  let _ ← (ProofBench.bench trials maxSize).toIO core {env}
