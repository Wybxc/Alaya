import Svr.Verification.Check
import BorrowClients
import CompilerTest.Contract

namespace SafeProvider

set_option maxHeartbeats 100000000
set_option maxRecDepth 16384

#svr_link "../../../../examples/target/alaya/borrowing/safe.json" using BorrowClients

open CompilerTest.Model.Selection

theorem chosen : VerifiedView checked.«borrowing::safe::larger_mut».image .maximum := by
  refine view_of_contract checked.«borrowing::safe::larger_mut».view rfl ?_ ?_
  · intro p hp
    exact ⟨⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2, trivial⟩, rfl, trivial⟩
  · intro p r post
    simp [checked.«borrowing::safe::larger_mut».spec, Svr.Spec.PublicSpec.contract,
      Svr.Spec.PublicSpec.clauses, Svr.Rust.Scalar.eval, Svr.Rust.Op.apply,
      Svr.Semantics.fits, Svr.Semantics.bit, input, Svr.Logic.get_snapshot,
      Svr.Verification.read_list, Svr.Rust.Signature.inputs, Svr.Rust.RustType.target,
      Svr.Rust.RustType.pointee?, Svr.Rust.RustType.leaves, Svr.Rust.RustType.leavesOf,
      Svr.Rust.RustType.scalar?, Svr.Rust.RustType.scalars] at post
    simp only [Policy.accepts]
    omega

theorem firstView : VerifiedView checked.«borrowing::first::first».image .first := by
  refine view_of_contract checked.«borrowing::first::first».view rfl ?_ ?_
  · intro p hp
    exact ⟨⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2, trivial⟩, rfl, trivial⟩
  · intro p r post
    simp [checked.«borrowing::first::first».spec, Svr.Spec.PublicSpec.contract,
      Svr.Spec.PublicSpec.clauses, Svr.Rust.Scalar.eval, Svr.Rust.Op.apply,
      Svr.Semantics.fits, Svr.Semantics.bit, input, Svr.Logic.get_snapshot,
      Svr.Verification.read_list, Svr.Rust.Signature.inputs, Svr.Rust.RustType.target,
      Svr.Rust.RustType.pointee?, Svr.Rust.RustType.leaves, Svr.Rust.RustType.leavesOf,
      Svr.Rust.RustType.scalar?, Svr.Rust.RustType.scalars] at post
    simp only [Policy.accepts]
    omega

theorem verified : Implements .larger instances.larger checked.«borrowing::safe::larger_mut».image :=
  check_larger chosen

theorem first : Implements .first instances.first checked.«borrowing::first::first».image :=
  first_verified firstView

run_meta do
  Svr.DependencyAudit.check [``verified]
    [``checked.«borrowing::safe::larger_mut».view, ``checked.«borrowing::safe::larger_mut».discharged,
     ``Svr.Logic.Spatial.SelectedField.modifyRelease, ``Svr.Logic.Spatial.readModifyRelease,
     ``Svr.Logic.Spatial.read, ``Svr.Logic.Spatial.writeRelease, ``Svr.Logic.Memory.lend,
     ``LifetimeLogic.Borrow.release, ``Svr.Logic.Spatial.write, ``Svr.Logic.Memory.update, ``Svr.Logic.Memory.At.read, ``Svr.Logic.Memory.At.write,
     ``Svr.Semantics.Radium.load_at, ``Svr.Semantics.Radium.store_at, ``larger_meaning] []
  Svr.DependencyAudit.check [``checked.«borrowing::client::increase_max».total]
    [``BorrowClients.checked.«borrowing::client::increase_max».cfg,
     ``checked.«borrowing::client::increase_max».sameSource,
     ``checked.«borrowing::client::increase_max».binding,
     ``checked.«borrowing::safe::larger_mut».provides,
     ``checked.«borrowing::client::increase_max».framed, ``Noel.total_adequacy,
     ``Svr.Logic.Spatial.Triple.step, ``Svr.Logic.Spatial.instruction, ``Svr.Logic.Spatial.compute, ``Svr.Logic.Authorized.update, ``Svr.Logic.Observations.update,
     ``LifetimeLogic.Authority.fresh, ``LifetimeLogic.Authority.transition, ``Noel.Ghost.Heap.store,
     ``Svr.Logic.Covers.realizes, ``Svr.Logic.Permits.observe, ``LifetimeLogic.Trace.observe] []
  Svr.DependencyAudit.check [``checked.«borrowing::scoped::bump_twice».total]
    [``BorrowClients.checked.«borrowing::scoped::bump_twice».cfg,
     ``checked.«borrowing::scoped::bump_twice».sameSource,
     ``checked.«borrowing::scoped::bump_twice».binding,
     ``checked.«borrowing::safe::larger_mut».provides,
     ``checked.«borrowing::scoped::bump_twice».framed, ``Noel.total_adequacy,
     ``Svr.Logic.Spatial.Triple.step, ``Svr.Logic.Spatial.instruction, ``Svr.Logic.Spatial.compute, ``Svr.Logic.Authorized.update, ``Svr.Logic.Observations.update,
     ``LifetimeLogic.Authority.fresh, ``LifetimeLogic.Authority.transition, ``Noel.Ghost.Heap.store,
     ``Svr.Logic.Covers.realizes, ``Svr.Logic.Permits.observe, ``LifetimeLogic.Trace.observe] []

end SafeProvider
