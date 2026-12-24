/-
name: APFSeeker_TheReaderBuiltFromTheSignedEntriesAndAReaderThatFitsTheMarks
title: The reader built from the signed entries and a reader that fits the marks
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 373 (Closet seeker/373), 23 December 2026, 14:33. The part that quotes the tree is left out and the module quoted is used in its place. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: evaluate, calibrated. At given ends.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheTableOfSamplesFromRawMarksAndWhatFitsIt
import Theorems.Thm_APFSeeker_The_paid_comparisons_on_raw_marks_give_the_same_table_of_samples_as_any_making_and_at_every_precision_they_fit_just_the_ordered_reading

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

/-- Assemble an answer from the two signed entries per ring. -/
def evaluate (x y : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ where
  toFun M := (∑ i, signs (M *ᵥ x) i * signs y i) / 2
  map_add' M N := by
    have add (i : Rd n) :
        signs ((M + N) *ᵥ x) i = signs (M *ᵥ x) i + signs (N *ᵥ x) i := by
      rw [add_mulVec]
      unfold signs
      split <;> simp <;> ring
    simp only [add,add_mul,Finset.sum_add_distrib,add_div]
  map_smul' a M := by
    have scale (i : Rd n) : signs ((a • M) *ᵥ x) i = a * signs (M *ᵥ x) i := by
      rw [smul_mulVec]
      unfold signs
      split <;> simp <;> ring
    simp only [scale,mul_assoc,← Finset.mul_sum,RingHom.id_apply,smul_eq_mul,mul_div_assoc]

def calibrated (j : Rd n) (x y : Fin n → ℂ) (A : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ) : Prop :=
  ∀ w, fits δ C j w x y (A (ract w))

end Seeker.Raw373
