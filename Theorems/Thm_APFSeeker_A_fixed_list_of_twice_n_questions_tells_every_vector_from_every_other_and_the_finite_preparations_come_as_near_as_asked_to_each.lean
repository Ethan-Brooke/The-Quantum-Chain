/-
name: APFSeeker_A_fixed_list_of_twice_n_questions_tells_every_vector_from_every_other_and_the_finite_preparations_come_as_near_as_asked_to_each
title: A fixed list of twice n questions tells every vector from every other, and the finite preparations come as near as asked to each
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 374 (Closet seeker/374), 23 December 2026, 15:05. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 unitTest, separates, answered, identify, dense: with the reference counted in.
note: P11 stays counted.  No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheFixedListOfQuestionsAndItsAnswers
import Theorems.Thm_APFSeeker_Two_inputs_agree_in_every_comparison_with_themselves_after_every_represented_run_exactly_when_they_differ_by_one_common_unit_number
import Definitions.Def_APFSeeker_TwoVectorsThatDifferByOneCommonUnitNumber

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

theorem unitTest (x y : Fin n → ℂ) :
    tally [] x y = dual x y := by
  change evaluate x y (1 : Matrix (Fin n) (Fin n) ℂ) = _
  rw [expand,one_mulVec]
  rfl

/-- A single list of 2n fixed real questions works on the entire completion. -/
theorem separates (j : Rd n) : Function.Injective (panelRead j) := by
  intro x y h
  have f : dual x = dual y := by
    apply LinearMap.ext_on (spans j)
    rintro _ ⟨i,rfl⟩
    rw [← unitTest,← unitTest]
    exact congrFun h i
  funext i
  have entry (t : ℂ) (v : Fin n → ℂ) : dual v (Pi.single i t) = (v i * conj t).re := by
    change (∑ k, (v k * conj ((Pi.single i t : Fin n → ℂ) k)).re) = _
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  have pin (t : ℂ) : (x i * conj t).re = (y i * conj t).re := by
    rw [← entry,← entry,f]
  apply Complex.ext
  · simpa using pin 1
  · simpa using pin Complex.I

include hd hC in
theorem answered (j : Rd n) (p : RawBatch n) :
    askPanel δ j p = panelRead j (number δ C j p) := by
  funext i
  have e : point ofMarks δ C j (testBatch j i) = phases (panel j i) := by
    rw [point,bill_recovery ofMarks δ C hC]
    change ((1:ℕ):ℝ)⁻¹ • recovered δ j [panel j i] = _
    rw [Bill367.singleton δ hd,Nat.cast_one,inv_one,one_smul]
  have a := (Find372.one ofMarks δ C hC j [] (readList p) (testBatch j i)).trans
    (normalized ofMarks δ C hC hd j [] (readList p) (testBatch j i))
  rw [e] at a
  simpa only [askPanel,panelRead,number,testBatch,Nat.mul_one] using a

include hd hC in
theorem identify (j : Rd n) (p q : RawBatch n) :
    askPanel δ j p = askPanel δ j q ↔ number δ C j p = number δ C j q := by
  rw [answered δ C hC hd,answered δ C hC hd,(separates j).eq_iff]

include hd hC in
theorem dense (j : Rd n) : Dense (Set.range (number δ C j)) := by
  intro x
  apply closure_mono _ (point_dense ofMarks δ C hC hd j x)
  rintro _ ⟨p,rfl⟩
  obtain ⟨u,rfl⟩ := onto p
  exact ⟨u,rfl⟩

end Seeker.Raw374
