/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_TheClockTrialForSignedCircuitRecords
title: Clock trial in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, ClockTrial140.lean and its original source and build records.
statement: Defines clock trial data for signed circuit records, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_clock_bill_statements_for_signed_circuit_records
import Theorems.Thm_APFSeeker_the_clock_number_statements_for_signed_circuit_records
import Theorems.Thm_APFSeeker_the_clock_probe_statements_for_signed_circuit_records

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

def service (C : NNReal) (hr : Respects C) (b : Bool) : Prop :=
  (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
  sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
  sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ InClass C gTwo (start site b named83) sameWord.val ∧
  Executes step Coupling.trial (start site b named83) (flatFinish named83) ∧
  step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
  cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
  Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83)

def outcome (C : NNReal) (hr : Respects C) (x s : Room) (k : Fin 2) : Prop :=
  Executes step serveThenSettle89 x s ∧ satisfies C hr s ∧ held (context89 s.2 k) ∧
  Executes step (move k) s (finish k s) ∧
  Executes step (whole k) x (finish k s) ∧ InClass C gTwo x ⟨gTwo,whole k⟩ ∧
  satisfies C hr (finish k s) ∧
  reading (now (context89 (finish k s).2 k)) = reading (now (context89 s.2 k)) ∧
  reading (other (context89 (finish k s).2 k)) = -reading (other (context89 s.2 k)) ∧
  ¬held (context89 (finish k s).2 k) ∧ charge (whole k) = keys ∧
  (∀ ε, bill86 ε (whole k) = 3*ε) ∧
  (∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,(whole k).append u⟩ ↔
       (∃ v, Executes step u (finish k s) v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo)

end Seeker.ClockTrial140
