/-
APF Foundation Ledger — private research, Seeker 225
name: APFSeeker_the_common_seven_key_preparation_and_each_flight_keep_the_original_trial
title: Both launches carry the original seven key history through every subsequent admission test
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, First224.
statement: Both launches carry the original seven key history through every subsequent admission test. The choice of preparation is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_paid_launches_have_one_book_and_literal_marks_and_each_runs_from_the_same_cut
import Theorems.Thm_APFSeeker_seven_keys_for_both_inputs_and_eight_for_either_fresh_record
import Theorems.Thm_APFSeeker_the_two_full_home_tasks_survive_each_reference_and_signal_operation

set_option autoImplicit false

namespace Seeker.Relative225

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst madeFirstF)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (flight)
open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.First224 (cut early five)
open Seeker.Homes223 (full)

theorem price (C : NNReal) (x y : Room) (w : Word Fr gTwo gTwo)
    (e : Executes step w x y) (paid : Finset (Rec gTwo)) (cost : charge w = paid)
    (n : NNReal) (h : calibration gTwo paid = n) :
    (∀ ε, bill86 ε w = n * ε) ∧ (InClass C gTwo x ⟨gTwo,w⟩ ↔ n ≤ cap C gTwo) ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,w.append u⟩ ↔
      (∃ z, Executes step u y z) ∧ calibration gTwo (paid ∪ charge u) ≤ cap C gTwo := by
  refine ⟨?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [cost,h,mul_comm]
  · change ((∃ z, Executes step w x z) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [cost,h,and_iff_right ⟨_,e⟩]
  · intro t u
    rw [Close124.fitsAfter C w e,cost]

theorem commonStart (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := FirstPairRecord.start site b named83
    let s := source named83
    Executes step prepare x s ∧ full C hr s ∧ s.1.2 = common ∧
    s.1.2 site remote = j (-32) 0 0 (-32) ∧
    (∀ a, s.1.1 (addr site a) = true) ∧ charge prepare = seven ∧
    (∀ ε, bill86 ε prepare = 7 * ε) ∧ (InClass C gTwo x ⟨gTwo,prepare⟩ ↔ 7 ≤ cap C gTwo) ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,prepare.append u⟩ ↔
      (∃ z, Executes step u s z) ∧ calibration gTwo (seven ∪ charge u) ≤ cap C gTwo := by
  intro x s
  have r := prepared C hc hr b named83
  have corner : s.1.2 site remote = j (-32) 0 0 (-32) :=
    (congrArg (fun F : JField => F site remote) r.2).trans returnValue
  exact ⟨r.1,fullSource C hr named83,r.2,corner,sourceEntry named83,setupCost,
    price C x s prepare r.1 seven setupCost 7 sevenCount⟩

theorem journey (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b a : Bool) :
    let x := FirstPairRecord.start site b named83
    let s := stop a named83
    Executes step (path a) x s ∧ full C hr s ∧ s.1.2 = arrived a ∧
    s.1.1 = (source named83).1.1 ∧ s.2 = (source named83).2 ∧
    charge (path a) = seven ∧ (∀ ε, bill86 ε (path a) = 7 * ε) ∧
    (InClass C gTwo x ⟨gTwo,path a⟩ ↔ 7 ≤ cap C gTwo) ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,(path a).append u⟩ ↔
      (∃ z, Executes step u s z) ∧ calibration gTwo (seven ∪ charge u) ≤ cap C gTwo := by
  intro x s
  have h := (transport C hc hr b a named83).2.2
  exact ⟨h.1,fullStop C hr a named83,h.2.1,h.2.2.1,h.2.2.2,pathCost a,
    price C x s (path a) h.1 seven (pathCost a) 7 sevenCount⟩

end Seeker.Relative225
