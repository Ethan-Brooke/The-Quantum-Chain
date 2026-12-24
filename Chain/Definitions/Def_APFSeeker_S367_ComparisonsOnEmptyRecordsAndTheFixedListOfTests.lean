/-
name: APFSeeker_S367_ComparisonsOnEmptyRecordsAndTheFixedListOfTests
title: Comparisons on empty records, their centered prices, and the fixed list of tests
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 367, 23 December 2026, Ethan's P11 assignment. Master 76b141c58995, BASIS 71. Closet seeker/367-p11-bills-20261223, message 367; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: definitions only.
statement: The greatest draw, its centered price, and the fixed family of comparisons at a clear cut.
note: Bears on P11, which stays counted. Rebuilt held-ring world. No assumption of a physical selector of the greatest draw.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFAuditor_with_the_holds_of_a_test_fixed_before_the_preparation_one_greatest_draw_is_admitted_and_its_bill_is_the_score_less_half_of_the_whole
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_which_closed_experiments_count_and_the_score_of_a_family_of_them_is_its_bill_less_half_of_the_whole

set_option autoImplicit false

namespace Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

variable {n : ℕ}

/-- Test the same pattern e after the inserted word, leaving ring 0 alone. -/
def path (w : List (RMove n)) (e : Outs n) : List (Hold n) := holdsOf w ++ [toSeat e]

/-- Outputs offered by the terminal draw, computed here to prove the menu theorem. -/
def lastSet (w : List (RMove n)) (e p : Outs n) : Finset (Rd n) :=
  marked (doneTo (path w e) p)

/-- The *whole* calibration of the original closed word, including the run. -/
noncomputable def cash (δ : NNReal) (w : List (RMove n)) (e p : Outs n) : ℝ :=
  calibration δ n (resource n ⟨n, testWord (path w e) (lastSet w e p)⟩)

/-- Center each comparison separately. Summation uses fresh launches. -/
noncomputable def tab (δ : NNReal) (w : List (RMove n)) (P : List (Outs n)) (e : Outs n) : ℝ :=
  (P.map fun p => cash δ w e p - (δ : ℝ) * n).sum

def high (n : ℕ) : Outs n := fun _ => true

def lower (j : Rd n) : Outs n := fun i => if i = j then false else true

/-- Exactly 2n test indices. One slot is the all-positive test. -/
def panel (j i : Rd n) : Outs n := if i = j then high n else lower i

/-- Recover a coordinate by a bill difference, or the missing one by subtraction. -/
noncomputable def reconstruct (δ : NNReal) (j : Rd n) (b : Rd n → ℝ) (i : Rd n) : ℝ :=
  if i = j then
    2 * b j / (δ : ℝ) - ∑ k ∈ Finset.univ.erase j, (b j - b k) / (δ : ℝ)
  else (b j - b i) / (δ : ℝ)

noncomputable def prices (δ : NNReal) (j : Rd n) (P : List (Outs n)) : Rd n → ℝ :=
  fun i => tab δ [] P (panel j i)

/-- Complex coordinates are introduced last, from the two reconstructed counts. -/
noncomputable def asNumber (v : Rd n → ℝ) : Fin n → ℂ := fun i =>
  ⟨-(v (i,false) + v (i,true)) / 2, (v (i,false) - v (i,true)) / 2⟩

noncomputable def recovered (δ : NNReal) (j : Rd n) (P : List (Outs n)) : Fin n → ℂ :=
  asNumber (reconstruct δ j (prices δ j P))

end Seeker.Bill367
