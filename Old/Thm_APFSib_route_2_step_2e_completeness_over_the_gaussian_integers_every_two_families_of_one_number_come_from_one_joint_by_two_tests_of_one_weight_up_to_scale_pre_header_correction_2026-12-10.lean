/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-07; not gated, not reviewed)
name: Thm_APFSib_route_2_step_2e_completeness_over_the_gaussian_integers_every_two_families_of_one_number_come_from_one_joint_by_two_tests_of_one_weight_up_to_scale
title: Route 2, step 2e. Completeness over the Gaussian integers: every two families of one number come from one
 joint by two second-way tests of one weight, up to a common scale
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The builder's PLAN of 2026-12-07 13:12, step 2e, assigned to this seat by his MSG 148 on
 the author's direction of 13:04 ("Type this up as the plan, send to sib and assign work then proceed"); the
 author to this seat, 13:21: "See note from builder". A direction; not a ruling. Row 473 (pass 442) for the
 setting: a joint is the second way's number for each of the first way's two headings, a second-way test is an
 operation of orthogonal columns of one weight, and the first way's number is the sum of its family's members'
 outer products.
status: PROVED, of matrices over any commutative ring with an involution, and over the Gaussian integers. A
 family of two first-way members is written as a 2x2 matrix with the members as columns; its number is V * Vᴴ.
 Not yet tied to row 473's own definitions (`stokes`, `numFirst`, `OrthoCols`): that waits on this seat's match
 of row 473.
statement: in words.
 1. For any V and W of one number, the test adj V * W has orthogonal columns of weight det V * star (det V).
 2. The test det V times the identity has the same weight.
 3. So from the joint V, those two tests leave det V times V and det V times W.
 4. Over the Gaussian integers that weight is the norm of det V, nought only when det V is.
 5. When the determinant is nought, the test built from the first rows carries one family to the other, with
    weight the square of the first row's weight; and likewise from the second rows.
 6. A row's weight over the Gaussian integers is nought only when the row is.
 7. Two families of one number have determinants of one norm, so both are nought or neither is.
 8. So every two families of one number, the first not nought, come from one joint by two second-way tests of
    one weight, not nought, up to a common scale, not nought. No square root is needed.
note: This is the integer form of the Hughston-Jozsa-Wootters theorem for two members. It answers the PLAN's §7
 caution: the tests relating two factorisations are Gaussian-rational, and clearing denominators keeps
 them integral. WHAT IT DOES NOT SHOW. That route 2 bears on the families end: the builder's NOTE on pass 442
 withdraws step 2f, since the ring's families add coherently. That no signalling holds of any reading. Families
 of more than two members: tests on a two-headed second way leave two. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace APFSib.CompletenessOverTheIntegers

open Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]

/-- The test `adj V * W` has orthogonal columns of one weight `det V * star (det V)`. -/
theorem the_adjugate_test_has_orthogonal_columns_of_one_weight (V W : Matrix n n R)
    (h : V * Vᴴ = W * Wᴴ) :
    (adjugate V * W) * (adjugate V * W)ᴴ = (V.det * star V.det) • (1 : Matrix n n R) := by
  have hV : Vᴴ * (adjugate V)ᴴ = star V.det • (1 : Matrix n n R) := by
    rw [← conjTranspose_mul, adjugate_mul, conjTranspose_smul, conjTranspose_one]
  calc (adjugate V * W) * (adjugate V * W)ᴴ
      = adjugate V * (W * Wᴴ) * (adjugate V)ᴴ := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = adjugate V * V * (Vᴴ * (adjugate V)ᴴ) := by rw [← h]; simp only [Matrix.mul_assoc]
    _ = (V.det * star V.det) • (1 : Matrix n n R) := by
        rw [hV, adjugate_mul, smul_mul_smul_comm, Matrix.one_mul]

/-- The scalar test `det V • 1` has orthogonal columns of the same weight. -/
theorem the_scalar_test_has_orthogonal_columns_of_the_same_weight (V : Matrix n n R) :
    (V.det • (1 : Matrix n n R)) * (V.det • (1 : Matrix n n R))ᴴ =
      (V.det * star V.det) • (1 : Matrix n n R) := by
  rw [conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, Matrix.one_mul]

/-- **2e.** Two families of one number come from one joint, `V`, by two tests of one weight, up to the
common scale `det V`. -/
theorem two_families_of_one_number_come_from_one_joint_by_two_tests_up_to_scale (V W : Matrix n n R)
    (h : V * Vᴴ = W * Wᴴ) :
    (V * (V.det • (1 : Matrix n n R)) = V.det • V ∧
      V * (adjugate V * W) = V.det • W) ∧
    (V.det • (1 : Matrix n n R)) * (V.det • (1 : Matrix n n R))ᴴ =
      (V.det * star V.det) • (1 : Matrix n n R) ∧
    (adjugate V * W) * (adjugate V * W)ᴴ = (V.det * star V.det) • (1 : Matrix n n R) := by
  refine ⟨⟨?_, ?_⟩, the_scalar_test_has_orthogonal_columns_of_the_same_weight V,
    the_adjugate_test_has_orthogonal_columns_of_one_weight V W h⟩
  · rw [Matrix.mul_smul, Matrix.mul_one]
  · rw [← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul]

/-- Over the Gaussian integers the common weight is the norm of `det V`, which is not nought when `det V`
is not. -/
theorem over_the_gaussian_integers_the_weight_is_the_norm_of_the_determinant
    (V : Matrix (Fin 2) (Fin 2) GaussianInt) (hV : V.det ≠ 0) :
    V.det * star V.det = ((Zsqrtd.norm V.det : ℤ) : GaussianInt) ∧ Zsqrtd.norm V.det ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [Zsqrtd.norm_eq_mul_conj]
  · exact fun h0 => hV ((Zsqrtd.norm_eq_zero_iff (by norm_num) V.det).mp h0)


section Degenerate

variable {S : Type*} [CommRing S] [StarRing S]

/-- The test built from a row `(p, q)`: rows `(p, q)` and `(-star q, star p)`. -/
theorem the_row_test_has_orthogonal_columns (p q : S) :
    (!![p, q; -star q, star p])ᴴ * !![p, q; -star q, star p] =
      (p * star p + q * star q) • (1 : Matrix (Fin 2) (Fin 2) S) ∧
    !![p, q; -star q, star p] * (!![p, q; -star q, star p])ᴴ =
      (p * star p + q * star q) • (1 : Matrix (Fin 2) (Fin 2) S) := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;> ring

/-- **2e, when the determinant is nought.** If `V` and `W` have one number and determinant nought, the test
`M = Aᴴ * B`, with `A` and `B` built from the first rows of `V` and `W`, has orthogonal columns of weight
`N ^ 2`, and `V * M = N • W`, where `N` is the weight of `V`'s first row. -/
theorem when_the_determinant_is_nought_the_row_test_carries_one_family_to_the_other
    (V W : Matrix (Fin 2) (Fin 2) S) (h : V * Vᴴ = W * Wᴴ) (hV : V.det = 0) (hW : W.det = 0) :
    V * ((!![V 0 0, V 0 1; -star (V 0 1), star (V 0 0)])ᴴ * !![W 0 0, W 0 1; -star (W 0 1), star (W 0 0)]) =
      (V 0 0 * star (V 0 0) + V 0 1 * star (V 0 1)) • W ∧
    ((!![V 0 0, V 0 1; -star (V 0 1), star (V 0 0)])ᴴ * !![W 0 0, W 0 1; -star (W 0 1), star (W 0 0)]) *
      ((!![V 0 0, V 0 1; -star (V 0 1), star (V 0 0)])ᴴ * !![W 0 0, W 0 1; -star (W 0 1), star (W 0 0)])ᴴ =
      ((V 0 0 * star (V 0 0) + V 0 1 * star (V 0 1)) *
        (V 0 0 * star (V 0 0) + V 0 1 * star (V 0 1))) • (1 : Matrix (Fin 2) (Fin 2) S) := by
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at e00 e01 e10
  rw [Matrix.det_fin_two] at hV hW
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    · ring
    · ring
    · linear_combination (W 0 0) * e10 - star (W 0 1) * hV - (W 1 0) * e00 + star (W 0 1) * hW
    · linear_combination (W 0 1) * e10 + star (W 0 0) * hV - (W 1 1) * e00 - star (W 0 0) * hW
  · obtain ⟨hA, -⟩ := the_row_test_has_orthogonal_columns (V 0 0) (V 0 1)
    obtain ⟨-, hB⟩ := the_row_test_has_orthogonal_columns (W 0 0) (W 0 1)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc _ = (!![V 0 0, V 0 1; -star (V 0 1), star (V 0 0)])ᴴ *
          (!![W 0 0, W 0 1; -star (W 0 1), star (W 0 0)] * (!![W 0 0, W 0 1; -star (W 0 1), star (W 0 0)])ᴴ) *
          !![V 0 0, V 0 1; -star (V 0 1), star (V 0 0)] := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hB, ← e00, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hA, smul_smul]

/-- The same from the second row, for when the first row of `V` is nought. -/
theorem when_the_determinant_is_nought_the_second_row_test_carries_one_family_to_the_other
    (V W : Matrix (Fin 2) (Fin 2) S) (h : V * Vᴴ = W * Wᴴ) (hV : V.det = 0) (hW : W.det = 0) :
    V * ((!![V 1 0, V 1 1; -star (V 1 1), star (V 1 0)])ᴴ * !![W 1 0, W 1 1; -star (W 1 1), star (W 1 0)]) =
      (V 1 0 * star (V 1 0) + V 1 1 * star (V 1 1)) • W ∧
    ((!![V 1 0, V 1 1; -star (V 1 1), star (V 1 0)])ᴴ * !![W 1 0, W 1 1; -star (W 1 1), star (W 1 0)]) *
      ((!![V 1 0, V 1 1; -star (V 1 1), star (V 1 0)])ᴴ * !![W 1 0, W 1 1; -star (W 1 1), star (W 1 0)])ᴴ =
      ((V 1 0 * star (V 1 0) + V 1 1 * star (V 1 1)) *
        (V 1 0 * star (V 1 0) + V 1 1 * star (V 1 1))) • (1 : Matrix (Fin 2) (Fin 2) S) := by
  have hP : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) S) * !![0, 1; 1, 0] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hPs : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) S)ᴴ = !![0, 1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  have h' : (!![0, 1; 1, 0] * V) * (!![0, 1; 1, 0] * V)ᴴ = (!![0, 1; 1, 0] * W) * (!![0, 1; 1, 0] * W)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc V, ← Matrix.mul_assoc W, h]
  have dV : (!![0, 1; 1, 0] * V).det = 0 := by rw [Matrix.det_mul, hV, mul_zero]
  have dW : (!![0, 1; 1, 0] * W).det = 0 := by rw [Matrix.det_mul, hW, mul_zero]
  obtain ⟨e1, e2⟩ := when_the_determinant_is_nought_the_row_test_carries_one_family_to_the_other _ _ h' dV dW
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, zero_mul, one_mul,
    zero_add] at e1 e2
  refine ⟨?_, e2⟩
  have := congrArg (fun X => (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) S) * X) e1
  simp only [← Matrix.mul_assoc, hP, Matrix.one_mul, Matrix.mul_smul] at this
  rw [← Matrix.mul_assoc]
  exact this

end Degenerate

section Gaussian

/-- A row's weight over the Gaussian integers is the sum of its entries' norms, and it is nought only when
the row is. -/
theorem a_rows_weight_is_nought_only_when_the_row_is (p q : GaussianInt) (h : p ≠ 0 ∨ q ≠ 0) :
    p * star p + q * star q ≠ 0 := by
  intro h0
  have hn : ((Zsqrtd.norm p + Zsqrtd.norm q : ℤ) : GaussianInt) = 0 := by
    rw [Int.cast_add, ← Zsqrtd.norm_eq_mul_conj, ← Zsqrtd.norm_eq_mul_conj] at *
    exact h0
  have hz : Zsqrtd.norm p + Zsqrtd.norm q = 0 := by exact_mod_cast hn
  have hp := Zsqrtd.norm_nonneg (by norm_num) p
  have hq := Zsqrtd.norm_nonneg (by norm_num) q
  rcases h with h | h
  · exact h ((Zsqrtd.norm_eq_zero_iff (by norm_num) p).mp (by omega))
  · exact h ((Zsqrtd.norm_eq_zero_iff (by norm_num) q).mp (by omega))

/-- Families of one number have determinants of one norm, so both are nought or neither is. -/
theorem families_of_one_number_have_determinants_of_one_norm (V W : Matrix (Fin 2) (Fin 2) GaussianInt)
    (h : V * Vᴴ = W * Wᴴ) : V.det = 0 ↔ W.det = 0 := by
  have e : V.det * star V.det = W.det * star W.det := by
    have := congrArg Matrix.det h
    rwa [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_conjTranspose] at this
  rw [← Zsqrtd.norm_eq_zero_iff (by norm_num) V.det, ← Zsqrtd.norm_eq_zero_iff (by norm_num) W.det]
  have e' : ((Zsqrtd.norm V.det : ℤ) : GaussianInt) = ((Zsqrtd.norm W.det : ℤ) : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj, ← Zsqrtd.norm_eq_mul_conj] at e; exact e
  have : Zsqrtd.norm V.det = Zsqrtd.norm W.det := by exact_mod_cast e'
  rw [this]

/-- **2e over the Gaussian integers.** Every two families of one number, the first not nought, come from one
joint by two second-way tests of one weight, not nought, up to a common scale, not nought. -/
theorem every_two_families_of_one_number_come_from_one_joint_by_two_tests_up_to_scale
    (V W : Matrix (Fin 2) (Fin 2) GaussianInt) (h : V * Vᴴ = W * Wᴴ) (hV0 : V ≠ 0) :
    ∃ (J M₁ M₂ : Matrix (Fin 2) (Fin 2) GaussianInt) (c k : GaussianInt), c ≠ 0 ∧ k ≠ 0 ∧
      M₁ * M₁ᴴ = k • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) ∧
      M₂ * M₂ᴴ = k • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) ∧
      J * M₁ = c • V ∧ J * M₂ = c • W := by
  by_cases hd : V.det = 0
  · have hW := (families_of_one_number_have_determinants_of_one_norm V W h).mp hd
    by_cases hr : V 0 0 ≠ 0 ∨ V 0 1 ≠ 0
    · have hN := a_rows_weight_is_nought_only_when_the_row_is _ _ hr
      obtain ⟨e1, e2⟩ := when_the_determinant_is_nought_the_row_test_carries_one_family_to_the_other V W h hd hW
      refine ⟨V, (V 0 0 * star (V 0 0) + V 0 1 * star (V 0 1)) • 1, _, _, _, hN, mul_ne_zero hN hN,
        ?_, e2, ?_, e1⟩
      · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_mul_smul_comm, Matrix.one_mul]
        congr 1
        rw [star_add, star_mul, star_mul, star_star, star_star]
      · rw [Matrix.mul_smul, Matrix.mul_one]
    · have hr' : V 1 0 ≠ 0 ∨ V 1 1 ≠ 0 := by
        by_contra hc
        simp only [not_or, not_not] at hr hc
        apply hV0
        refine Matrix.ext (fun i j => ?_)
        fin_cases i <;> fin_cases j <;> simp [hr.1, hr.2, hc.1, hc.2]
      have hN := a_rows_weight_is_nought_only_when_the_row_is _ _ hr'
      obtain ⟨e1, e2⟩ :=
        when_the_determinant_is_nought_the_second_row_test_carries_one_family_to_the_other V W h hd hW
      refine ⟨V, (V 1 0 * star (V 1 0) + V 1 1 * star (V 1 1)) • 1, _, _, _, hN, mul_ne_zero hN hN,
        ?_, e2, ?_, e1⟩
      · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_mul_smul_comm, Matrix.one_mul]
        congr 1
        rw [star_add, star_mul, star_mul, star_star, star_star]
      · rw [Matrix.mul_smul, Matrix.mul_one]
  · obtain ⟨⟨e1, e2⟩, e3, e4⟩ := two_families_of_one_number_come_from_one_joint_by_two_tests_up_to_scale V W h
    have hk : V.det * star V.det ≠ 0 := by
      rw [(over_the_gaussian_integers_the_weight_is_the_norm_of_the_determinant V hd).1]
      exact_mod_cast (over_the_gaussian_integers_the_weight_is_the_norm_of_the_determinant V hd).2
    exact ⟨V, _, _, _, _, hd, hk, e3, e4, e1, e2⟩

end Gaussian

end APFSib.CompletenessOverTheIntegers
