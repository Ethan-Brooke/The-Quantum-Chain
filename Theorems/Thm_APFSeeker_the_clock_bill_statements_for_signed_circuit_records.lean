/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_the_clock_bill_statements_for_signed_circuit_records
title: Clock bill in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, ClockBill140.lean and its original source and build records.
statement: Establishes clock bill results for signed circuit records, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheClockBillForSignedCircuitRecords

set_option autoImplicit false

namespace Seeker.ClockBill140

open LawsOfForm APFPaper1.Continuation APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFOne.FirstPairRecord (start)

open APFOne.OccupiedFlight (charge charge_append)

open APFPaper5.K1.SideAndRing (held)

open Seeker.ClockWire140 Seeker.HeldClock140

open Seeker.Domain089 (afterService89 serveThenSettle89 context89)

open Seeker.Return (cls satisfies)

open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)

open Seeker.Pair083 (named83)

open Seeker.Dispatch (keys)

open Seeker.Price086 (bill86)

theorem extend (k : Fin 2) (C : NNReal) (x s : Seeker.Dispatch.Room)
    (served : Executes step serveThenSettle89 x s) (paid : charge serveThenSettle89 = keys)
    (ad : InClass C gTwo x ⟨gTwo,serveThenSettle89⟩) :
    Executes step (whole k) x (finish k s) ∧ InClass C gTwo x ⟨gTwo,whole k⟩ ∧
    charge (whole k) = keys ∧ (∀ ε, bill86 ε (whole k) = 3*ε) ∧
    (∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,(whole k).append u⟩ ↔
       (∃ v, Executes step u (finish k s) v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) := by
  have done : Executes step (whole k) x (finish k s) :=
    (executes_append step serveThenSettle89 (move k) x (finish k s)).2 ⟨s,served,ClockWire140.runs k s⟩
  have total : charge (whole k) = keys := by rw [whole,charge_append,paid,emptyCharge,Finset.union_empty]
  have capOk := ad.2
  change calibration gTwo (charge serveThenSettle89) ≤ cap C gTwo at capOk
  rw [paid] at capOk
  refine ⟨done,⟨⟨_,done⟩,?_⟩,total,?_,?_⟩
  · change calibration gTwo (charge (whole k)) ≤ cap C gTwo
    rw [total]; exact capOk
  · intro ε
    change ε * calibration gTwo (charge (whole k)) = 3*ε
    rw [total,ServingMotion.exact_bill site,mul_comm]
  · intro t u
    rw [Close124.fitsAfter C (whole k) done, total]

end Seeker.ClockBill140
