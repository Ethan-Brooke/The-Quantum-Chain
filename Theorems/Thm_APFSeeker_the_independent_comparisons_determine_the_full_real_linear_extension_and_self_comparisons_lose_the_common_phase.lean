/-
name: APFSeeker_the_independent_comparisons_determine_the_full_real_linear_extension_and_self_comparisons_lose_the_common_phase
title: The independent comparisons determine the full real linear extension, and self comparisons lose the common phase
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 367, 23 December 2026, Ethan's P11 assignment. Master 76b141c58995, BASIS 71. Closet seeker/367-p11-bills-20261223, message 367; research, carried under record 196. The body is as filed, but for one library fact, that the complex plane has two real dimensions, which is proved in the file; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: The fixed tests form a real basis. There is exactly one real bilinear comparison agreeing with their centred bills, for each inserted run. Independent tests distinguish a relative quarter turn.
note: Bears on P11, which stays counted. Rebuilt held-ring world. No assumption of a physical selector of the greatest draw.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Theorems.Thm_APFSeeker_the_numbers_recovered_from_bills_turn_with_the_rings_and_give_the_two_ended_reading_for_every_run

set_option autoImplicit false

namespace Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

variable {n : ℕ}

/-- The very same finite tests, viewed as preparations, are linearly independent over the reals. -/
theorem independence (j : Rd n) : LinearIndependent ℝ (fun i => phases (panel j i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let a : Rd n → (Fin n → ℂ) → ℝ := fun i x =>
    (if i.2 then -(x i.1).im else (x i.1).im) - (x i.1).re
  have sign : ∀ (i : Rd n) (p : Outs n), a i (phases p) = if p i then 1 else -1 := by
    rintro ⟨r,b⟩ p
    cases b <;> cases hx : p (r,false) <;> cases hy : p (r,true) <;>
      norm_num [a, phases, hx, hy, ph]
  have linear : ∀ i, a i (∑ k, g k • phases (panel j k)) =
      ∑ k, g k * a i (phases (panel j k)) := by
    rintro ⟨r,b⟩
    cases b <;> simp [a, Finset.sum_apply, Complex.re_sum, Complex.im_sum, Complex.real_smul,
      mul_sub, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have step : ∀ i, (∑ k, g k) - (if i = j then 0 else 2 * g i) = 0 := by
    intro i
    have formula : ∀ k, g k * a i (phases (panel j k)) =
        g k - (if k = i then (if i = j then 0 else 2 * g k) else 0) := by
      intro k
      rw [sign]
      by_cases he : k = i
      · subst k
        by_cases h : i = j <;> simp [panel, high, lower, h]
        ring
      · rw [if_neg he]
        by_cases h : k = j
        · simp [panel, high, h]
        · simp [panel, lower, h, Ne.symm he]
    have eq := linear i
    rw [hg, show a i 0 = 0 by simp [a]] at eq
    simpa only [formula, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] using eq.symm
  have s : ∑ k, g k = 0 := by simpa using step j
  have off : ∀ i, i ≠ j → g i = 0 := by
    intro i h
    have eq := step i
    rw [if_neg h, s] at eq
    linarith
  intro i
  by_cases he : i = j
  · subst i
    rw [Finset.sum_eq_single j (fun k _ hk => off k hk) (by simp)] at s
    exact s
  · exact off i he

theorem spans (j : Rd n) :
    Submodule.span ℝ (Set.range fun i => phases (panel j i)) = ⊤ := by
  have : Module.Finite ℝ ℂ := Module.Finite.of_basis Complex.basisOneI
  have two : Module.finrank ℝ ℂ = 2 := by rw [Module.finrank_eq_card_basis Complex.basisOneI]; rfl
  apply (independence j).span_eq_top_of_card_eq_finrank'
  rw [Module.finrank_pi_fintype]
  simp [two]

/-- The exact extension property. Real bilinearity is the class of extensions
being compared. No assertion of a preparation for arbitrary complex coordinates. -/
theorem extension (δ : NNReal) (hd : 0 < δ) (j : Rd n) (w : List (RMove n)) :
    ∃ B : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) →ₗ[ℝ] ℝ,
      (∀ k l, (δ : ℝ) * B (phases (panel j k)) (phases (panel j l)) =
        cash δ w (panel j l) (panel j k) - (δ : ℝ) * n) ∧
      (∀ x y, B x y = twoEnded x y (ract w)) ∧
      ∀ A : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) →ₗ[ℝ] ℝ,
        (∀ k l, (δ : ℝ) * A (phases (panel j k)) (phases (panel j l)) =
          cash δ w (panel j l) (panel j k) - (δ : ℝ) * n) → A = B := by
  let D : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x y => twoEnded x y (ract w))
      (fun x x' y => twoEnded_add_in x x' y _)
      (by intro c x y; simp [twoEnded, Matrix.mulVec_smul, dotProduct_smul])
      (fun x y y' => twoEnded_add_out x y y' _)
      (by intro c x y; simp [twoEnded, smul_dotProduct])
  have fit : ∀ k l, (δ : ℝ) * D (phases (panel j k)) (phases (panel j l)) =
      cash δ w (panel j l) (panel j k) - (δ : ℝ) * n := by
    intro k l
    rw [ordered δ hd j, singleton δ hd, singleton δ hd]
    rfl
  refine ⟨D, fit, fun _ _ => rfl, ?_⟩
  intro B ok
  apply LinearMap.ext_on (spans j)
  rintro _ ⟨k,rfl⟩
  apply LinearMap.ext_on (spans j)
  rintro _ ⟨l,rfl⟩
  have nz : (δ : ℝ) ≠ 0 := (show 0 < (δ : ℝ) by exact_mod_cast hd).ne'
  exact mul_left_cancel₀ nz ((ok k l).trans (fit k l).symm)

/-- Turning both relative patterns preserves their price. With the test left in place,
turning only the preparation loses half the full price on any positive number of rings. -/
theorem fixed_test (δ : NNReal) (hd : 0 < δ) (j : Rd n) (p : Outs n) :
    cash δ [] (cknock p) (cknock p) = cash δ [] p p ∧
    cash δ [] p (cknock p) = (δ : ℝ) * n ∧ cash δ [] p (cknock p) < cash δ [] p p := by
  have same : ∀ q : Outs n, cash δ [] q q = (δ : ℝ) * (n * 2 : ℝ) := by
    intro q
    rw [calibration_eq]
    change (δ : ℝ) * (alike q q : ℝ) = _
    simp [alike]
  have eq : ∀ r : Fin n,
      (if p (r,false) = cknock p (r,false) then (1 : ℝ) else -1) +
      (if p (r,true) = cknock p (r,true) then (1 : ℝ) else -1) = 0 := by
    intro r
    cases hx : p (r,false) <;> cases hy : p (r,true) <;> norm_num [cknock, hx, hy]
  have half : cash δ [] p (cknock p) = (δ : ℝ) * n := by
    apply sub_eq_zero.mp
    rw [centered, Fintype.sum_prod_type]
    simp [add_comm, eq]
  rw [same, same, half]
  have ht : 0 < n := Nat.zero_lt_of_lt j.1.isLt
  have d : 0 < (δ : ℝ) := by exact_mod_cast hd
  have t : 0 < (n : ℝ) := by exact_mod_cast ht
  exact ⟨rfl, rfl, mul_lt_mul_of_pos_left (by linarith) d⟩

end Seeker.Bill367
