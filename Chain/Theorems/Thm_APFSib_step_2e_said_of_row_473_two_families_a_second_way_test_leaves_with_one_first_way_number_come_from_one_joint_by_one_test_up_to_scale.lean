/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-07; not gated, not reviewed)
name: APFSib_step_2e_said_of_row_473_two_families_a_second_way_test_leaves_with_one_first_way_number_come_from_one_joint_by_one_test_up_to_scale
title: Step 2e said of row 473. Two families a second-way test leaves, of one first-way number, come from one
 joint by one test, up to scale
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The builder's PLAN of 2026-12-07 13:12, step 2e, assigned to this seat by his MSG 148
 on the author's direction of 13:04; the author to this seat, 13:21: "See note from builder". A direction; not
 a ruling. Row 473 (pass 442): `numFirst`, `famFirst`, `actSecond`, `OrthoCols`, `nmul`, and the Gisin schema's
 hypothesis `hcomplete`. This seat's 2e file of 13:33, and its reading of joints as matrices.
status: PROVED, of row 473's definitions. Nothing is derived from the six inputs.
statement: in words.
 1. Doing a second-way operation on a joint is multiplying its matrix by the matrix of the operation's rows.
 2. Two joints with one first-way number have matrices with one product with their own conjugate transpose.
 3. A matrix whose product with its conjugate transpose is a whole number k times the identity gives, by its
    rows, an operation of orthogonal columns of weight k.
 4. Scaling a joint's matrix by a Gaussian integer c multiplies each member of its family by the norm of c.
 5. So for any two joints of one first-way number, the first not nought, there is one operation of
    orthogonal columns of a positive weight k that turns the first joint into one whose family is the second's
    family, each member multiplied by a positive whole number. That is row 473's `hcomplete`, with m = 1, for
    the families second-way tests leave.
 6. So the Gisin schema of row 473 holds for families of joints with no completeness hypothesis: a reading that
    does not see a positive scale and does not signal takes the families of two joints of one first-way
    number, the first not nought, as one.
 7. As typed in row 473, `hcomplete` is false, since a list of one member is no joint's family.
note: Row 473's `the_gisin_schema` asks `hcomplete` of every two lists of numbers of one sum. This file gives it
 for the lists that are families of joints, which is the domain row 473's steering is about. As typed there,
 `hcomplete` also ranges over lists that are no joint's family (one member, or a member that is not a
 product), and for those it cannot hold, since every `famFirst` has two members (statement 7). So the schema as
 typed can never be applied; statement 6 is the form that can. Offered to the
 builder. WHAT IT DOES NOT SHOW. That any reading does not signal. Anything of the ring's families, which add
 coherently (NOTE on pass 442). No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_JointsAtAPlaceAsTwoByTwoGaussianIntegerMatricesAndASecondWayOperationAsTheMatrixOfItsRows
import Theorems.Thm_APFSib_route_2_step_2e_completeness_over_the_gaussian_integers_every_two_families_of_one_number_come_from_one_joint_by_two_tests_of_one_weight_up_to_scale
import Theorems.Thm_APFPaper5_K3_steering_at_a_place_no_second_way_operation_signals_to_the_first_two_second_way_tests_leave_two_families_of_one_number_and_a_reading_that_does_not_signal_takes_them_as_one

set_option autoImplicit false

namespace APFSib.TwoEOfRow473

open APFPaper6.TurnRule3 APFPaper5.K3.Steering APFSib.JointsAsMatrices APFSib.CompletenessOverTheIntegers Matrix

/-- **1. A second-way operation is right multiplication by the matrix of its rows.** -/
theorem a_second_way_operation_is_multiplying_by_the_matrix_of_its_rows (A B : Num4)
    (J : APFPaper6.TwoWays.Joint2) : toM (APFPaper6.TwoWays.actSecond A B J) = toM J * opM A B := by
  refine Matrix.ext (fun i j => ?_)
  fin_cases i <;> fin_cases j <;>
    simp [toM, opM, rowOf, APFPaper6.TwoWays.actSecond, APFPaper6.TwoWays.opOn, APFPaper6.TwoWays.cmul,
      nadd, Matrix.mul_apply, Fin.sum_univ_two] <;>
    refine Zsqrtd.ext ?_ ?_ <;> simp <;> ring

/-- The entries of a joint's matrix times its conjugate transpose, read off its first-way number. -/
theorem the_gram_entries_are_read_off_the_first_ways_number (J : APFPaper6.TwoWays.Joint2) :
    2 * ((toM J * (toM J)ᴴ) 0 0).re = (numFirst J).r + (numFirst J).x ∧
    ((toM J * (toM J)ᴴ) 0 0).im = 0 ∧
    2 * ((toM J * (toM J)ᴴ) 1 1).re = (numFirst J).r - (numFirst J).x ∧
    ((toM J * (toM J)ᴴ) 1 1).im = 0 ∧
    2 * ((toM J * (toM J)ᴴ) 0 1).re = (numFirst J).y ∧
    2 * ((toM J * (toM J)ᴴ) 0 1).im = (numFirst J).z ∧
    2 * ((toM J * (toM J)ᴴ) 1 0).re = (numFirst J).y ∧
    2 * ((toM J * (toM J)ᴴ) 1 0).im = -(numFirst J).z := by
  simp only [toM, rowOf, numFirst, memberOn, stokes, nadd, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- **2. Two joints of one first-way number have one Gram matrix.** -/
theorem two_joints_of_one_first_way_number_have_one_gram_matrix (J J' : APFPaper6.TwoWays.Joint2)
    (h : numFirst J = numFirst J') : toM J * (toM J)ᴴ = toM J' * (toM J')ᴴ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := the_gram_entries_are_read_off_the_first_ways_number J
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := the_gram_entries_are_read_off_the_first_ways_number J'
  rw [h] at a1 a3 a5 a6 a7 a8
  refine Matrix.ext (fun i j => ?_)
  fin_cases i <;> fin_cases j <;> refine Zsqrtd.ext ?_ ?_ <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega

/-- **3. A matrix whose Gram matrix is `k` times the identity gives an operation of orthogonal columns of
weight `k`.** -/
theorem rows_of_one_weight_and_orthogonal_give_an_operation_of_orthogonal_columns
    (M : Matrix (Fin 2) (Fin 2) GaussianInt) (k : ℤ) (h : M * Mᴴ = ((k : ℤ) : GaussianInt) • (1 : Matrix _ _ _)) :
    OrthoCols k (numOfRow (M 0)) (numOfRow (M 1)) ∧ opM (numOfRow (M 0)) (numOfRow (M 1)) = M := by
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), smul_eq_mul, mul_one,
    mul_zero] at e00 e01
  have r00 := congrArg Zsqrtd.re e00
  have r01 := congrArg Zsqrtd.re e01
  have i01 := congrArg Zsqrtd.im e01
  simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star,
    Zsqrtd.re_intCast, Zsqrtd.re_zero, Zsqrtd.im_zero] at r00 r01 i01
  have e11 := congrFun (congrFun h 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] at e11
  have r11 := congrArg Zsqrtd.re e11
  simp only [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_intCast] at r11
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [weight, numOfRow]; linarith
  · simp only [weight, numOfRow]; linarith
  · simp only [numOfRow]; linarith
  · simp only [numOfRow]; linarith
  · refine Matrix.ext (fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [opM, rowOf, numOfRow]

/-- A joint read as a matrix and back is the joint. -/
theorem a_joint_read_as_a_matrix_and_back_is_the_joint (J : APFPaper6.TwoWays.Joint2) : ofM (toM J) = J := by
  simp [ofM, toM, rowOf, numOfRow]

/-- **4. Scaling a joint's matrix by `c` multiplies each member of its family by the norm of `c`.** -/
theorem scaling_a_joints_matrix_multiplies_each_member_by_the_norm (c : GaussianInt)
    (J : APFPaper6.TwoWays.Joint2) :
    famFirst (ofM (c • toM J)) = (famFirst J).map (nmul (Zsqrtd.norm c)) := by
  simp only [famFirst, memberOn, stokes, ofM, numOfRow, toM, rowOf, nmul, Zsqrtd.norm, List.map_cons,
    List.map_nil, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul,
    Zsqrtd.re_mul, Zsqrtd.im_mul]
  refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩ <;>
    refine Num4.ext ?_ ?_ ?_ ?_ <;> ring

/-- The test of 2e, as one existence over the Gaussian integers: `V * M = c • W` with `M * Mᴴ` the norm of `c`
times the identity. -/
theorem one_test_carries_one_family_to_the_other_up_to_scale (V W : Matrix (Fin 2) (Fin 2) GaussianInt)
    (h : V * Vᴴ = W * Wᴴ) (hV0 : V ≠ 0) :
    ∃ (M : Matrix (Fin 2) (Fin 2) GaussianInt) (c : GaussianInt), c ≠ 0 ∧
      M * Mᴴ = ((Zsqrtd.norm c : ℤ) : GaussianInt) • (1 : Matrix _ _ _) ∧ V * M = c • W := by
  by_cases hd : V.det = 0
  · have hW := (families_of_one_number_have_determinants_of_one_norm V W h).mp hd
    by_cases hr : V 0 0 ≠ 0 ∨ V 0 1 ≠ 0
    · have hN := a_rows_weight_is_nought_only_when_the_row_is _ _ hr
      obtain ⟨e1, e2⟩ :=
        when_the_determinant_is_nought_the_row_test_carries_one_family_to_the_other V W h hd hW
      refine ⟨_, _, hN, ?_, e1⟩
      rw [e2, Zsqrtd.norm_eq_mul_conj, star_add, star_mul, star_mul, star_star, star_star]
    · have hr' : V 1 0 ≠ 0 ∨ V 1 1 ≠ 0 := by
        by_contra hc
        simp only [not_or, not_not] at hr hc
        apply hV0
        refine Matrix.ext (fun i j => ?_)
        fin_cases i <;> fin_cases j <;> simp [hr.1, hr.2, hc.1, hc.2]
      have hN := a_rows_weight_is_nought_only_when_the_row_is _ _ hr'
      obtain ⟨e1, e2⟩ :=
        when_the_determinant_is_nought_the_second_row_test_carries_one_family_to_the_other V W h hd hW
      refine ⟨_, _, hN, ?_, e1⟩
      rw [e2, Zsqrtd.norm_eq_mul_conj, star_add, star_mul, star_mul, star_star, star_star]
  · obtain ⟨⟨-, e2⟩, -, e4⟩ := two_families_of_one_number_come_from_one_joint_by_two_tests_up_to_scale V W h
    refine ⟨_, _, hd, ?_, e2⟩
    rw [e4, Zsqrtd.norm_eq_mul_conj]

/-- **5. Row 473's `hcomplete`, for the families second-way tests leave.** -/
theorem hcomplete_holds_for_the_families_of_joints (J₁ J₂ : APFPaper6.TwoWays.Joint2)
    (h : numFirst J₁ = numFirst J₂) (h0 : toM J₁ ≠ 0) :
    ∃ (J : APFPaper6.TwoWays.Joint2) (A B : Num4) (k m n : ℤ), 0 < k ∧ 0 < m ∧ 0 < n ∧ OrthoCols k A B ∧
      famFirst J = (famFirst J₁).map (nmul m) ∧
      famFirst (APFPaper6.TwoWays.actSecond A B J) = (famFirst J₂).map (nmul n) := by
  obtain ⟨M, c, hc, hM, hVM⟩ := one_test_carries_one_family_to_the_other_up_to_scale (toM J₁) (toM J₂)
    (two_joints_of_one_first_way_number_have_one_gram_matrix J₁ J₂ h) h0
  have hpos : 0 < Zsqrtd.norm c := by
    rcases (Zsqrtd.norm_nonneg (by norm_num) c).lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd ((Zsqrtd.norm_eq_zero_iff (by norm_num) c).mp heq.symm) hc
  obtain ⟨hO, hop⟩ := rows_of_one_weight_and_orthogonal_give_an_operation_of_orthogonal_columns M _ hM
  refine ⟨J₁, numOfRow (M 0), numOfRow (M 1), Zsqrtd.norm c, 1, Zsqrtd.norm c, hpos, one_pos, hpos, hO, ?_, ?_⟩
  · have : nmul 1 = id := by funext q; simp [nmul]
    rw [this, List.map_id]
  · have e : APFPaper6.TwoWays.actSecond (numOfRow (M 0)) (numOfRow (M 1)) J₁ = ofM (c • toM J₂) := by
      rw [← a_joint_read_as_a_matrix_and_back_is_the_joint (APFPaper6.TwoWays.actSecond _ _ J₁),
        a_second_way_operation_is_multiplying_by_the_matrix_of_its_rows, hop, hVM]
    rw [e, scaling_a_joints_matrix_multiplies_each_member_by_the_norm]

/-- **6. So the Gisin schema needs no completeness hypothesis for families of joints:** a reading of families
that does not see a positive whole-number scale and that no second-way operation of orthogonal columns of a
positive weight changes takes the families of any two joints of one first-way number, the first not nought,
as one. -/
theorem the_gisin_schema_for_families_of_joints_with_completeness_proved {O : Type} (obj : List Num4 → O)
    (hscale : ∀ (k : ℤ) (F : List Num4), 0 < k → obj (F.map (nmul k)) = obj F)
    (hns : ∀ (k : ℤ) (A B : Num4) (J : APFPaper6.TwoWays.Joint2), 0 < k → OrthoCols k A B →
      obj (famFirst (APFPaper6.TwoWays.actSecond A B J)) = obj (famFirst J))
    (J₁ J₂ : APFPaper6.TwoWays.Joint2) (h : numFirst J₁ = numFirst J₂) (h0 : toM J₁ ≠ 0) :
    obj (famFirst J₁) = obj (famFirst J₂) := by
  obtain ⟨J, A, B, k, m, n, hk, hm, hn, hO, e1, e2⟩ := hcomplete_holds_for_the_families_of_joints J₁ J₂ h h0
  rw [← hscale m _ hm, ← e1, ← hns k A B J hk hO, e2, hscale n _ hn]

/-- **7. As typed in row 473, `hcomplete` is false:** it asks it of every two lists of one sum, and a list of
one member is no joint's family. So the schema there can never be applied; statement 6 is the form that
can. -/
theorem row_473s_hcomplete_as_typed_is_false :
    ¬ ∀ F G : List Num4, sumN F = sumN G →
      ∃ (J : APFPaper6.TwoWays.Joint2) (A B : Num4) (k m n : ℤ), 0 < k ∧ 0 < m ∧ 0 < n ∧ OrthoCols k A B ∧
        famFirst J = F.map (nmul m) ∧ famFirst (APFPaper6.TwoWays.actSecond A B J) = G.map (nmul n) := by
  intro hc
  obtain ⟨J, A, B, k, m, n, -, -, -, -, e1, -⟩ := hc [⟨1, 0, 0, 0⟩] [⟨1, 0, 0, 0⟩] rfl
  have := congrArg List.length e1
  simp [famFirst] at this

end APFSib.TwoEOfRow473
