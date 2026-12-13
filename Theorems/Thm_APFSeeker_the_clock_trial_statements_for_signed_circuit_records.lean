/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_the_clock_trial_statements_for_signed_circuit_records
title: Clock trial in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, ClockTrial140.lean and its original source and build records.
statement: The original named writer and keeper run. The independent original task remains satisfied after the same-trial wire on either selected ring.
-/
import Definitions.Def_APFSeeker_TheClockTrialForSignedCircuitRecords

set_option autoImplicit false

namespace Seeker.ClockTrial140

open APFPaper1.Continuation APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFOne.FirstPairRecord (start)

open APFOne.OccupiedFlight (charge)

open APFPaper5.K1.SideAndRing (held)

open Seeker.ClockWire140 Seeker.ClockBill140 Seeker.HeldClock140

open Seeker.Domain089 (afterService89 serveThenSettle89 context89)

open Seeker.Return (cls satisfies)

open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)

open Seeker.Pair083 (named83)

open Seeker.Dispatch (Room keys)

open Seeker.Price086 (bill86)

private theorem exactOutcome (C : NNReal) (hr : Respects C) (x s : Room) (k : Fin 2)
    (run : Executes step serveThenSettle89 x s) (paid : charge serveThenSettle89 = keys)
    (ad : InClass C gTwo x ⟨gTwo,serveThenSettle89⟩) (met : satisfies C hr s)
    (h : held (context89 s.2 k)) : outcome C hr x s k := by
  obtain ⟨go,allowed,total,bill,future⟩ := extend k C x s run paid ad
  obtain ⟨keep,flip,unheld⟩ := selective k s h
  exact ⟨run,met,h,ClockWire140.runs k s,go,allowed,task C hr k s met,keep,flip,
    unheld,total,bill,@future⟩

/-- The original named writer and keeper run. The independent original task remains
    satisfied after the same-trial wire on either selected ring. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    service C hr b ∧ outcome C hr (start site b named83) (afterService89 named83) k := by
  obtain ⟨owner,member,id,ad,original,_,_,wrt,_,carrier,keeper,_,_,_,served,allowed,paid,_,met,_,both⟩ :=
    Domain089.namedFirst89 C hc hr b
  have src : service C hr b := ⟨owner,member,id,ad,original,wrt,carrier,keeper⟩
  exact ⟨src,exactOutcome C hr _ _ k served paid allowed met (both k)⟩

end Seeker.ClockTrial140
