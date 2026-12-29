import Svr.Verification.Check
import BorrowClients
import Validation.Model.Contract

namespace SafeProvider

set_option maxHeartbeats 100000000
set_option maxRecDepth 16384

#svr_link "../../../target/alaya/borrowing/safe.json" using BorrowClients

open Svr.Model.Selection

theorem verified : Implements .larger instances.larger checked.«borrowing::safe::larger_mut».image :=
  check_larger checked.«borrowing::safe::larger_mut».view

theorem first : Implements .first instances.first checked.«borrowing::first::first».image :=
  first_verified checked.«borrowing::first::first».view

run_meta do
  Svr.DependencyAudit.check [``verified]
    [``checked.«borrowing::safe::larger_mut».view, ``checked.«borrowing::safe::larger_mut».refinement,
     ``Svr.Logic.Spatial.writeRelease, ``larger_meaning] []
  Svr.DependencyAudit.check [``checked.«borrowing::client::increase_max».total]
    [``BorrowClients.checked.«borrowing::client::increase_max».cfg,
     ``checked.«borrowing::client::increase_max».sameSource,
     ``checked.«borrowing::client::increase_max».binding,
     ``checked.«borrowing::safe::larger_mut».provides,
     ``checked.«borrowing::client::increase_max».framed, ``Noel.total_adequacy] []
  Svr.DependencyAudit.check [``checked.«borrowing::scoped::bump_twice».total]
    [``BorrowClients.checked.«borrowing::scoped::bump_twice».cfg,
     ``checked.«borrowing::scoped::bump_twice».sameSource,
     ``checked.«borrowing::scoped::bump_twice».binding,
     ``checked.«borrowing::safe::larger_mut».provides,
     ``checked.«borrowing::scoped::bump_twice».framed, ``Noel.total_adequacy] []

end SafeProvider
