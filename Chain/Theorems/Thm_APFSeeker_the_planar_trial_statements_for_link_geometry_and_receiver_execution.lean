/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_planar_trial_statements_for_link_geometry_and_receiver_execution
title: Planar trial in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, PlanarTrial142.lean and its original source and build records.
statement: The common experiment starts before the unchanged B06 service. On every input the pickup executes; the final successful native make and reread require the fifth key.
-/
import Theorems.Thm_APFSeeker_the_bill_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.PlanarTrial142

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Trial142 (context tick reached flight flightRun flightCharge carried physicalField served uniqueEnd)

open Seeker.TrialField140 (liftRoom)

open Seeker.Interference142 (pickup detector)

open Seeker.Domain089 (afterService89)

open Seeker.Pair083 (named83)

open Seeker.Dispatch (keys)

open Seeker.Return (satisfies)

/-- The common experiment starts before the unchanged B06 service. On every input the
pickup executes; the final successful native make and reread require the fifth key. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) (A : Flux) :
    let L := Patterns139.links A
    let x := liftRoom L (start site b named83)
    let z := liftRoom L (served k)
    let serviceWord := Knock132.wholeWord k
    let early := serviceWord.append throughPickup
    let active := A 0 2 + A 0 1 ≠ 0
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
        (∃ t, Executes stepQO u (terminal z) t) ∧
        calibration gTwo (paid ∪ charge u) ≤ cap C gTwo) :=
  bundle C hc hr b k (Patterns139.links A) _ (toMid A k) (scanIff A k)

end Seeker.PlanarTrial142
