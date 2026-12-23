/-
name: APFSeeker_Among_readers_that_are_real_linear_in_the_matrix_the_paid_comparisons_on_raw_marks_leave_just_one_also_at_unequal_ends
title: Among readers that are real linear in the matrix the paid comparisons on raw marks leave just one, also at unequal ends
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 373 (Closet seeker/373), 23 December 2026, 14:33. The part that quotes the tree is left out and the module quoted is used in its place. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 only: with no formula of the chain in it.
note: P11 stays counted. That the reader is real linear is a premise. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheReaderBuiltFromTheSignedEntriesAndAReaderThatFitsTheMarks
import Theorems.Thm_APFSeeker_The_paid_comparisons_on_raw_marks_give_the_same_table_of_samples_as_any_making_and_at_every_precision_they_fit_just_the_ordered_reading
import Definitions.Def_APFSeeker_TheTableOfSamplesFromRawMarksAndWhatFitsIt

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw373

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370 APFSib.K2OneRun Astra.MergeReread Seeker.Link371 Seeker.Find372

open APFOne (gTwo cap)

variable {n : ℕ} (δ : NNReal) (C : ℕ → NNReal) (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g)

include hC in
/-- Among real-linear readers in the intervening operator, all marked
    comparisons together force one reader, even at off-diagonal ends. -/
theorem only (hd : 0 < δ) (j : Rd n) (x y : Fin n → ℂ) (A : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ) :
    calibrated δ C j x y A ↔ A = evaluate x y := by
  constructor
  · intro h
    apply LinearMap.ext_on (run_span n)
    rintro _ ⟨w,rfl⟩
    exact (allPairs δ C hC hd j w x y _).mp (h w)
  · rintro rfl w
    exact (allPairs δ C hC hd j w x y _).mpr rfl

end Seeker.Raw373
