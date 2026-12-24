/-
name: APFSeeker_The_numbers_had_from_original_launches_are_the_completed_scores_of_370_and_once_signal_and_reference_are_joined_the_two_cases_have_the_same_instructions_in_one_order
title: The numbers had from original launches are the completed scores of 370, and once signal and reference are joined the two cases have the same instructions in one order
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 372 (Closet seeker/372), 23 December 2026, 14:15. The two files that quote the tree are left out and the modules quoted are used in their place. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. counted, original: the score over the reference price.
 2. joined, sameInstructions, sizes, casesPaid: the two cases, apart and joined.
note: P11 stays counted. No turn and no chance is read from it. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheUsualTestsAndTheComparisonFromTheTwoRooms
import Theorems.Thm_APFSeeker_In_a_merged_run_made_from_the_seat_the_reference_of_370_costs_its_raw_price_and_the_measured_signal_over_that_price_is_the_comparison
import Definitions.Def_APFSeeker_TheSignalAndTheReferenceOf370AsMembersOfAMergedRun

set_option autoImplicit false

noncomputable section

namespace Seeker.Find372

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370 APFSib.K2OneRun Astra.MergeReread Seeker.Link371

open APFOne (gTwo cap)

variable {n : ℕ} (m : Made) (δ : NNReal) (C : ℕ → NNReal)

variable (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g)

include m hC in
theorem counted (j : Rd n) (w : List (RMove n)) (p e : Batch n) :
    fromRooms δ j w p e =
    runScore (δ : ℝ) ordinary e.1 [w] p.1 / ((δ : ℝ) * (↑(p.2.val * e.2.val) : ℝ)) := by
  rw [fromRooms,signal,established,rawReference m δ C hC ordinary every_reading_has_a_test,
    meter m δ C hC,Nat.cast_mul,mul_assoc]

include m hC in
theorem original (B : NNReal) (ok : 5 ≤ cap B gTwo) (j : Rd n) (w : List (RMove n))
    (p e : Batch n) :
    scoreOf (pulse B) δ j w p e = fromRooms δ j w p e := by
  exact (agrees (pulse B) δ m C hC (fun x y => (detected B ok x y).1) j w p e).2.2.2.trans
    (comparison m δ C hC ordinary every_reading_has_a_test j w p e).symm

/-- A price is additive even if both groups sit in one undivided context. -/
theorem joined (Uo V : Members n) :
    price δ (Uo ++ V) = price δ Uo + price δ V := by
  simp only [price,wholeBill,marked_finish,List.map_append,List.sum_append]
  push_cast
  ring

/-- If we drop the role boundary, even the complete member instructions coincide. -/
theorem sameInstructions (T : Outs 2 → List (Hold 2)) :
    signal T [] pA eA ++ reference T axis pA eA =
    signal T [] pB eB ++ reference T axis pB eB := by rfl

/-- The original, separate contexts have different types. -/
theorem sizes :
    width (signal ordinary [] pA eA) = 8 ∧ width (reference ordinary axis pA eA) = 16 ∧
    width (signal ordinary [] pB eB) = 6 ∧ width (reference ordinary axis pB eB) = 18 :=
  ⟨rfl,rfl,rfl,rfl⟩

include m hC in
theorem casesPaid (B : NNReal) (ok : 5 ≤ cap B gTwo) (hd : 0 < δ) :
    price δ (signal ordinary [] pA eA) = 10 * (δ:ℝ) ∧
    price δ (reference ordinary axis pA eA) = 8 * (δ:ℝ) ∧
    price δ (signal ordinary [] pB eB) = 9 * (δ:ℝ) ∧
    price δ (reference ordinary axis pB eB) = 9 * (δ:ℝ) ∧
    fromRooms δ axis [] pA eA = 1/4 ∧ fromRooms δ axis [] pB eB = 1/3 := by
  have obs := fun x y => (detected B ok x y).1
  have ⟨a,b,c,d⟩ := twoScores (pulse B) obs δ hd
  have anchor (p e : Batch 2) : price δ (reference ordinary axis p e) =
      standard (pulse B) δ axis p e :=
    (rawReference m δ C hC ordinary every_reading_has_a_test axis p e).trans
      (agrees (pulse B) δ m C hC obs axis [] p e).2.2.1.symm
  have p1 := (anchor _ _).trans a
  have p2 := (anchor _ _).trans b
  rw [original m δ C hC B ok] at c d
  refine ⟨?_,p1,?_,p2,c,d⟩
  · rw [fromRooms,p1,div_eq_iff (by positivity)] at c
    rw [amount,sizes.1,c]
    ring
  · rw [fromRooms,p2,div_eq_iff (by positivity)] at d
    rw [amount,sizes.2.2.1,d]
    ring

end Seeker.Find372
