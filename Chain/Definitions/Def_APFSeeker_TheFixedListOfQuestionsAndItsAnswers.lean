/-
name: APFSeeker_TheFixedListOfQuestionsAndItsAnswers
title: The fixed list of questions and its answers
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 374 (Closet seeker/374), 23 December 2026, 15:05. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: dual, panelRead, testBatch, number, askPanel. Each is a terminal pattern.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TwoVectorsThatDifferByOneCommonUnitNumber
import Theorems.Thm_APFSeeker_Two_inputs_agree_in_every_comparison_with_themselves_after_every_represented_run_exactly_when_they_differ_by_one_common_unit_number

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw374

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370 APFSib.K2OneRun Astra.MergeReread Seeker.Link371 Seeker.Find372

open APFOne (gTwo cap)

open Seeker.Raw373

variable {n : ℕ} (δ : NNReal) (C : ℕ → NNReal) (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)

open scoped ComplexConjugate

def dual (x : Fin n → ℂ) : (Fin n → ℂ) →ₗ[ℝ] ℝ where
  toFun y := ∑ i, (x i * conj (y i)).re
  map_add' y z := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' t y := by
    simp only [RingHom.id_apply, Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Complex.mul_re]
    ring

def panelRead (j : Rd n) (x : Fin n → ℂ) (i : Rd n) :=
  tally [] x (phases (panel j i))

def testBatch (j i : Rd n) : Batch n := ([panel j i],⟨1,by decide⟩)

def number (j : Rd n) (p : RawBatch n) := point ofMarks δ C j (readList p)

def askPanel (j : Rd n) (p : RawBatch n) (i : Rd n) :=
  let L := group j [] (readList p) (testBatch j i)
  decode δ n (readList p).2.val (width L) (price δ L)

end Seeker.Raw374
