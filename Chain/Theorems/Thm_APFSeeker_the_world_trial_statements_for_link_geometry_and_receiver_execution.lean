/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_world_trial_statements_for_link_geometry_and_receiver_execution
title: World trial in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, WorldTrial142.lean and its original source and build records.
statement: Establishes world trial results for link geometry and receiver execution, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_world_cuts_statements_for_link_geometry_and_receiver_execution
import Theorems.Thm_APFSeeker_the_bill_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.WorldTrial142

open APFPaper1.Continuation APFPaper6 APFOne APFOne.Quarter Seeker.PlanarTrial142

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Trial142 (context reached flightRun carried physicalField served uniqueEnd)

open Seeker.TrialField140 (liftRoom)

open Seeker.Interference142 (pickup detector)

open Seeker.Pair083 (named83)

open Seeker.Dispatch (keys)

open Seeker.Return (satisfies)

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) (L : LinksQ) :
    let x := liftRoom L (start site b named83)
    let z := liftRoom L (served k)
    let serviceWord := Knock132.wholeWord k
    let early := serviceWord.append throughPickup
    let active := Ribbon142.contrast L ≠ 0
    HeldGrid138.OriginalRun C hr b k ∧
    Executes stepQO serviceWord x z ∧ InClassQO C gTwo x ⟨gTwo,serviceWord⟩ ∧
    Executes stepQO early x (mid z) ∧ charge early = insert pickAddr keys ∧
    (InClassQO C gTwo x ⟨context 5,early⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ t, Executes stepQO (full k) x t ↔ active ∧ t = terminal z) ∧
    charge (full k) = paid ∧ (∀ ε : NNReal, Price086.bill86 ε (full k) = 5*ε) ∧
    (InClassQO C gTwo x ⟨gTwo,full k⟩ ↔ active ∧ 5 ≤ cap C gTwo) ∧
    (active → satisfies C hr ((terminal z).1.1,(terminal z).2) ∧
      (terminal z).1.1.1 pickKey = true ∧ (terminal z).1.1.1 catchKey = true ∧
      ∀ {h : Ctx} (u : Word Fr gTwo h), InClassQO C gTwo x ⟨h,(full k).append u⟩ ↔
        (∃ t, Executes stepQO u (terminal z) t) ∧ calibration gTwo (paid ∪ charge u) ≤ cap C gTwo) :=
  PlanarTrial142.bundle C hc hr b k L (Ribbon142.contrast L ≠ 0) (middle L k) (scanReached L k)

end Seeker.WorldTrial142
