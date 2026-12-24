/-
name: APFSeeker_Two_inputs_agree_in_every_comparison_with_themselves_after_every_represented_run_exactly_when_they_differ_by_one_common_unit_number
title: Two inputs agree in every comparison with themselves after every represented run exactly when they differ by one common unit number
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 374 (Closet seeker/374), 23 December 2026, 15:05. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 expand, cell, gram, orbit, shadow: from the counts of outputs.
note: P11 stays counted.  No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TwoVectorsThatDifferByOneCommonUnitNumber
import Theorems.Thm_APFSeeker_Among_readers_that_are_real_linear_in_the_matrix_the_paid_comparisons_on_raw_marks_leave_just_one_also_at_unequal_ends
import Definitions.Def_APFSeeker_TheReaderBuiltFromTheSignedEntriesAndAReaderThatFitsTheMarks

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

theorem expand (x y : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    evaluate x y M = ∑ i, ((M *ᵥ x) i * conj (y i)).re := by
  change (∑ i, signs _ i * signs _ i) / 2 = _
  rw [Fintype.sum_prod_type, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp [signs,Complex.mul_re]
  ring

theorem cell (x y : Fin n → ℂ) (i j : Fin n) (z : ℂ) :
    evaluate x y (Matrix.single i j z) = (z * (x j * conj (y i))).re := by
  rw [expand, Matrix.single_mulVec, Finset.sum_eq_single i]
  · simp [mul_assoc]
  · intro k _ h
    simp [Function.update_of_ne h]
  · simp

theorem gram (x y : Fin n → ℂ) :
    evaluate x x = evaluate y y →
      ∀ i j, x j * conj (x i) = y j * conj (y i) := by
  intro h i j
  have same (z : ℂ) := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ =>
    A (Matrix.single i j z)) h
  have s (z : ℂ) : (z * (x j * conj (x i))).re = (z * (y j * conj (y i))).re := by
    rw [← cell,← cell]; exact same z
  apply Complex.ext
  · simpa only [one_mul] using s 1
  · simpa only [Complex.mul_re,Complex.I_re,Complex.I_im, zero_mul,one_mul,zero_sub,neg_inj] using s Complex.I

theorem orbit (x y : Fin n → ℂ) :
    evaluate x x = evaluate y y ↔ Rotates x y := by
  constructor
  · intro eq
    have g := gram x y eq
    by_cases h : ∃ i, x i ≠ 0
    · obtain ⟨i,xi⟩ := h
      have nz : x i * conj (x i) ≠ 0 := mul_ne_zero xi (by simpa using xi)
      refine ⟨y i / x i,?_,?_⟩
      · rw [map_div₀,div_mul_div_comm,← g i i,div_self nz]
      · intro k
        apply mul_right_cancel₀ nz
        calc
          y k * (x i * conj (x i)) = y i * (y k * conj (y i)) := by rw [g i i]; ring
          _ = (y i / x i * x k) * (x i * conj (x i)) := by rw [← g i k]; field_simp
    · push Not at h
      refine ⟨1,by simp,fun i => ?_⟩
      have t := g i i
      simp [h] at t
      simpa [h] using t
  · rintro ⟨u,hu,hy⟩
    have e : y = u • x := funext hy
    apply LinearMap.ext
    intro M
    rw [expand,expand,e,mulVec_smul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply,smul_eq_mul,map_mul]
    rw [mul_mul_mul_comm u _ (conj u),hu,one_mul]

/-- Following every represented run on the same endpoint detects exactly
    the orbit. There is no score axiom in this proof. -/
theorem shadow (x y : Fin n → ℂ) :
    (∀ w, tally w x x = tally w y y) ↔ Rotates x y := by
  rw [← orbit]
  constructor
  · intro h
    apply LinearMap.ext_on (run_span n)
    rintro _ ⟨w,rfl⟩
    exact h w
  · intro e w
    change evaluate x x (ract w) = evaluate y y (ract w)
    rw [e]

end Seeker.Raw374
