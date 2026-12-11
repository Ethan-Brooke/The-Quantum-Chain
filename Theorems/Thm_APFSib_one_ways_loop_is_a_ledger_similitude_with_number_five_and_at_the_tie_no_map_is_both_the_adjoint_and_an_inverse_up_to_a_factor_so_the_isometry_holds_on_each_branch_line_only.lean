/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_one_ways_loop_is_a_ledger_similitude_with_number_five_and_at_the_tie_no_map_is_both_the_adjoint_and_an_inverse_up_to_a_factor_so_the_isometry_holds_on_each_branch_line_only
title: This seat's lemmas (a) and (b) of MSG_115. (a) A ledger similitude, a map whose conjugate transpose times it is a positive number times a self-adjoint idempotent E, multiplies the weight form by that number on E, keeps it there once divided by the number's root, and composes with numbers multiplying; one way's loop word at every place under the tube form is one with number five on its making with the axis, five to the n + 1 when repeated, and divided by the root of five is a unit phase on the making. (b) At every place the tie's repeat acts on the two opposite corners by a matrix that is no similitude of the weight form, so no map is both a multiple of its adjoint and an inverse of it up to a factor; its two branch lines each carry a number of norm squared 160, one the other turned by i z or its conjugate, and are not orthogonal
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 19:46 Pacific: "Dive the physics on the isometric question - let's
 see what gauge and quantum have to say about the answer"; 20:01: "Write update to builder with thoughts on next steps
 for your lane"; 20:09: "Proceed". This seat's MSG_115 (its step 2) and the builder's MSG_116, which takes (a) and (b)
 as parts of row 79 restated, and his CORRECTION of 20:04. Paper 5's Supplement v7.33, the theorem "Reversible ledger
 isometry". This seat's S4 file (row 78). The builder's pass 256 (row 68), whose master's third and fourth parts give
 the tie's repeat on the opposite corners and its numbers.
status: Theorems about the SUPPLIED world of record under the tube form, about matrices of the joint, and about two-by-
 two matrices. No declared input is used. Nothing is derived from the inputs.
statement: in words.
 1. (a) If T's conjugate transpose times T is a real number lam times a self-adjoint idempotent E, then the weight of
    T x against T y is lam times that of E x against E y. With lam positive, T divided by the root of lam keeps the
    weight form read on E. Two such maps compose, numbers multiplying, when E times the second is the second.
 2. (a) At every place, one way's loop word's matrix L on the joint (row 78) has Lᴴ L = 5 E1, E1 L = L, so it
    multiplies the weight form by five on the first way's making with the axis, and divided by the root of five keeps
    it there; L to the n + 1 has number five to the n + 1; and L divided by the root of five is a number of norm one
    times E1.
 3. (b) At every place, on a joint held on the opposite corners, the tie's repeat (row 68) acts on those two corners
    by the corner matrix (the sign of the place times (-12 - 4i, -12 + 4i; 0, 12 - 4i) at even first coordinate,
    (-12 + 4i, 0; 12 - 4i, 12 + 4i) at odd).
 4. (b) The corner matrix's conjugate transpose times it is no complex multiple of the identity. So no map is both a
    nonzero multiple of its adjoint and an inverse of it up to a factor, and an inverse up to a nonzero factor, as
    the undoing words of rows 73 and 76 are, is no multiple of its adjoint.
 5. (b) Its two branch lines: (1, 0) and (-3 + i, 6) at even first coordinate, (0, 1) and (6, -3 + i) at odd, with
    numbers of norm squared 160, one the other turned by i z (or by its conjugate); the two lines are not orthogonal.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K3, or any of its clauses, is discharged. (a) restates Paper 5's isometry as a
 similitude; whether Paper 5 may be read so is the author's reading. On each branch line the corner matrix is a
 number times the line, so it is a similitude there with number 160; on the two-corner plane it is none, and only a
 different form, in which the branches are orthogonal, would make it one. The weight form on the corners is the
 restriction of the joint's weight form to the coordinates (with, against) and (against, with).
-/
import Definitions.Def_APFSib_TheTiesRepeatOnTheOppositeCornersAsAMatrixAtEveryPlace
import Theorems.Thm_APFSib_K3_clause_15_under_the_tube_form_the_undoing_word_is_the_ledger_adjoint_of_the_loop_word_and_its_inverse_only_up_to_five_and_a_gaussian_map_keeping_the_form_has_finite_order
import Theorems.Thm_APFOne_at_every_place_through_the_tie_a_joint_word_turns_one_branch_against_the_other_by_i_z_so_two_record_weights_tell_every_two_numbers_of_repeats_apart

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFOne.TubeForm Matrix Complex APFSib.Place
  APFSib.TubeLoops

namespace APFSib.Similitude

theorem wform_smul_smul (c : ℂ) (u v : Ix → ℂ) : wform (c • u) (c • v) = Complex.normSq c * wform u v := by
  unfold wform
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
    show star c * c = (Complex.normSq c : ℂ) by rw [Complex.normSq_eq_conj_mul_self]; rfl, Complex.re_ofReal_mul]

theorem wform_ofReal_smul_right (u v : Ix → ℂ) (r : ℝ) : wform u ((r : ℂ) • v) = r * wform u v := by
  unfold wform
  rw [dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem wform_through (T : Matrix Ix Ix ℂ) (x y : Ix → ℂ) : wform (T *ᵥ x) (T *ᵥ y) = wform x ((Tᴴ * T) *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, ← APFSib.Clause15.wform_conjTranspose Tᴴ x (T *ᵥ y), Matrix.conjTranspose_conjTranspose]

/-- A ledger similitude: a map whose conjugate transpose times it is a real number times a self-adjoint idempotent
E multiplies the weight form by that number, read on E. -/
theorem a_ledger_similitude_multiplies_the_weight_form (T E : Matrix Ix Ix ℂ) (lam : ℝ) (hE : Eᴴ = E)
    (hEE : E * E = E) (h : Tᴴ * T = (lam : ℂ) • E) (x y : Ix → ℂ) :
    wform (T *ᵥ x) (T *ᵥ y) = lam * wform (E *ᵥ x) (E *ᵥ y) := by
  rw [wform_through, h, Matrix.smul_mulVec, wform_ofReal_smul_right, wform_through, hE, hEE]

/-- With the number positive, the map divided by its root keeps the weight form, read on E. -/
theorem divided_by_its_root_it_keeps_the_weight_form (T E : Matrix Ix Ix ℂ) (lam : ℝ) (hlam : 0 < lam)
    (hE : Eᴴ = E) (hEE : E * E = E) (h : Tᴴ * T = (lam : ℂ) • E) (x y : Ix → ℂ) :
    wform ((((Real.sqrt lam)⁻¹ : ℝ) : ℂ) • (T *ᵥ x)) ((((Real.sqrt lam)⁻¹ : ℝ) : ℂ) • (T *ᵥ y)) =
      wform (E *ᵥ x) (E *ᵥ y) := by
  rw [wform_smul_smul, a_ledger_similitude_multiplies_the_weight_form T E lam hE hEE h, Complex.normSq_ofReal,
    ← mul_assoc]
  have hs : (Real.sqrt lam)⁻¹ * (Real.sqrt lam)⁻¹ * lam = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hlam.le, inv_mul_cancel₀ hlam.ne']
  rw [hs, one_mul]

/-- Similitudes compose, their numbers multiplying, when the second map lands on E. -/
theorem similitudes_compose (T1 T2 E : Matrix Ix Ix ℂ) (l1 l2 : ℝ) (h1 : T1ᴴ * T1 = (l1 : ℂ) • E)
    (h2 : T2ᴴ * T2 = (l2 : ℂ) • E) (hE2 : E * T2 = T2) :
    (T1 * T2)ᴴ * (T1 * T2) = ((l1 * l2 : ℝ) : ℂ) • E := by
  calc (T1 * T2)ᴴ * (T1 * T2) = T2ᴴ * (T1ᴴ * T1) * T2 := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = (l1 : ℂ) • (T2ᴴ * (E * T2)) := by
        rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = ((l1 * l2 : ℝ) : ℂ) • E := by
        rw [hE2, h2, smul_smul]; push_cast; ring_nf

theorem the_making_keeps_the_loop (c : ℂ) :
    makingM true true * firstM (c • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) =
      firstM (c • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) := by
  show firstM (single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) * firstM _ = _
  rw [← APFSib.Place.firstM_mul, Matrix.mul_smul, Matrix.single_mul_single_same, mul_one]

open Complex in
/-- (a) One way at every place: the loop word's matrix on the joint is a ledger similitude with number five on the
first way's making with the axis. So it multiplies the weight form by five there; divided by the root of five it
keeps the weight form there; n + 1 times over its number is five to the n + 1; and divided by the root of five it is
a unit phase times the making. -/
theorem one_ways_loop_is_a_ledger_similitude_at_every_place (p : V3) :
    let L := firstM (((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ))
    Lᴴ * L = ((5 : ℝ) : ℂ) • makingM true true ∧ makingM true true * L = L ∧
    (∀ x y : Ix → ℂ, wform (L *ᵥ x) (L *ᵥ y) = 5 * wform (makingM true true *ᵥ x) (makingM true true *ᵥ y)) ∧
    (∀ x y : Ix → ℂ, wform ((((Real.sqrt 5)⁻¹ : ℝ) : ℂ) • (L *ᵥ x)) ((((Real.sqrt 5)⁻¹ : ℝ) : ℂ) • (L *ᵥ y)) =
      wform (makingM true true *ᵥ x) (makingM true true *ᵥ y)) ∧
    (∀ n : ℕ, (L ^ (n + 1))ᴴ * L ^ (n + 1) = (((5 : ℝ) ^ (n + 1) : ℝ) : ℂ) • makingM true true) ∧
    ((((Real.sqrt 5)⁻¹ : ℝ) : ℂ) • L =
        ((((Real.sqrt 5)⁻¹ : ℝ) : ℂ) * ((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I)) • makingM true true ∧
      Complex.normSq ((((Real.sqrt 5)⁻¹ : ℝ) : ℂ) * ((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I)) = 1) := by
  intro L
  have hLL : Lᴴ * L = ((5 : ℝ) : ℂ) • makingM true true := by
    rw [show ((5 : ℝ) : ℂ) = 5 by norm_num]
    exact (APFSib.Clause15.the_factor_between_the_loop_word_and_its_adjoint_is_five_on_the_making p).2.2.2.2.1
  have hEL : makingM true true * L = L := the_making_keeps_the_loop _
  have hE := APFSib.Clause15.makingE_conjTranspose
  have hEE := APFSib.Clause15.makingE_mul_self
  have hpow : ∀ n : ℕ, (L ^ (n + 1))ᴴ * L ^ (n + 1) = (((5 : ℝ) ^ (n + 1) : ℝ) : ℂ) • makingM true true := by
    intro n
    induction n with
    | zero => rw [zero_add, pow_one, pow_one]; exact hLL
    | succ n ih =>
      rw [pow_succ L (n + 1), similitudes_compose _ _ _ _ _ ih hLL hEL, ← pow_succ]
  refine ⟨hLL, hEL, fun x y => a_ledger_similitude_multiplies_the_weight_form L _ 5 hE hEE hLL x y,
    fun x y => divided_by_its_root_it_keeps_the_weight_form L _ 5 (by norm_num) hE hEE hLL x y, hpow, ?_, ?_⟩
  · show _ • firstM _ = _
    rw [APFSib.JointLoops.firstM_turn, smul_smul]
  · rw [Complex.normSq_mul, Complex.normSq_ofReal, APFSib.Clause15.the_loop_number_has_norm_squared_five, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5), inv_mul_cancel₀ (by norm_num : (5 : ℝ) ≠ 0)]

end APFSib.Similitude

namespace APFSib.TieCorners

open Complex in
/-- The tie's repeat at every place, on a joint held on the opposite corners, acts on those corners by the corner
matrix (row 68's third part). -/
theorem the_tie_repeat_acts_on_the_opposite_corners_by_its_corner_matrix (p : V3) (J : APFPaper6.TwoWays.Joint2)
    (h0 : toC J (0, 0) = 0) (h1 : toC J (1, 1) = 0) :
    cornersOf (APFOne.TieEvery.tieRepeatAt p J) = cornerRepeat p *ᵥ cornersOf J := by
  obtain ⟨he, ho, -, -⟩ :=
    (APFOne.TieEvery.at_every_place_through_the_tie_two_record_weights_tell_every_two_numbers_of_repeats_apart p).2.2.1
      J h0 h1
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx
  · obtain ⟨e1, e2⟩ := he hx
    funext i
    fin_cases i
    · simp only [cornersOf, cornerRepeat, if_pos hx, mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
        smul_eq_mul, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
      rw [e1]
      ring
    · simp only [cornersOf, cornerRepeat, if_pos hx, mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
        smul_eq_mul, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
      rw [e2]
      ring
  · have hx' : ¬ p.x % 2 = 0 := by omega
    obtain ⟨e1, e2⟩ := ho hx
    funext i
    fin_cases i
    · simp only [cornersOf, cornerRepeat, if_neg hx', mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
        smul_eq_mul, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
      rw [e1]
      ring
    · simp only [cornersOf, cornerRepeat, if_neg hx', mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
        smul_eq_mul, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
      rw [e2]
      ring

open Complex in
/-- The corner matrix at every place is not a similitude of the weight form: its conjugate transpose times it is no
complex multiple of the identity. -/
theorem the_corner_matrix_is_no_similitude (p : V3) (c : ℂ) : (cornerRepeat p)ᴴ * cornerRepeat p ≠ c • 1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy
  all_goals
    simp [cornerRepeat, APFOne.TieEvery.tieSign, hx, hy, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.ext_iff] at h01

/-- No map is both a nonzero multiple of the corner matrix's adjoint and an inverse of it up to a factor. -/
theorem no_map_is_both_a_multiple_of_the_adjoint_and_an_inverse_up_to_a_factor (p : V3) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (c d : ℂ) (hc : c ≠ 0) (hU : U = c • (cornerRepeat p)ᴴ) (hUR : U * cornerRepeat p = d • 1) : False := by
  apply the_corner_matrix_is_no_similitude p (d / c)
  calc (cornerRepeat p)ᴴ * cornerRepeat p = c⁻¹ • (c • ((cornerRepeat p)ᴴ * cornerRepeat p)) := by
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = c⁻¹ • (d • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rw [← Matrix.smul_mul, ← hU, hUR]
    _ = (d / c) • 1 := by rw [smul_smul, div_eq_inv_mul]

open Complex in
/-- The two branches at every place: the corner matrix has two eigenlines, its two numbers have norm squared 160,
one is the other turned by i z (or its conjugate), and the two lines are not orthogonal under the weight form. -/
theorem the_two_branches_at_every_place (p : V3) :
    (p.x % 2 = 0 →
      cornerRepeat p *ᵥ ![1, 0] = (APFOne.TieEvery.tieSign p * (-12 - 4 * I)) • ![1, 0] ∧
      cornerRepeat p *ᵥ ![-3 + I, 6] = (APFOne.TieEvery.tieSign p * (12 - 4 * I)) • ![-3 + I, 6] ∧
      star ![(1 : ℂ), 0] ⬝ᵥ ![-3 + I, 6] ≠ 0) ∧
    (p.x % 2 = 1 →
      cornerRepeat p *ᵥ ![0, 1] = (APFOne.TieEvery.tieSign p * (12 + 4 * I)) • ![0, 1] ∧
      cornerRepeat p *ᵥ ![6, -3 + I] = (APFOne.TieEvery.tieSign p * (-12 + 4 * I)) • ![6, -3 + I] ∧
      star ![(0 : ℂ), 1] ⬝ᵥ ![6, -3 + I] ≠ 0) ∧
    Complex.normSq (APFOne.TieEvery.tieSign p) = 1 ∧
    Complex.normSq (-12 - 4 * I : ℂ) = 160 ∧ Complex.normSq (12 - 4 * I : ℂ) = 160 ∧
    Complex.normSq (-12 + 4 * I : ℂ) = 160 ∧ Complex.normSq (12 + 4 * I : ℂ) = 160 ∧
    (12 - 4 * I : ℂ) = (I * APFSib.ThreeFourFive.z) * (-12 - 4 * I) ∧
    (12 + 4 * I : ℂ) = (starRingEnd ℂ) (I * APFSib.ThreeFourFive.z) * (-12 + 4 * I) := by
  obtain ⟨hs, h1, h2, h3, h4, h5⟩ :=
    (APFOne.TieEvery.at_every_place_through_the_tie_two_record_weights_tell_every_two_numbers_of_repeats_apart p).2.2.2.1
  refine ⟨fun hx => ⟨?_, ?_, ?_⟩, fun hx => ⟨?_, ?_, ?_⟩, hs, h1, h2, h4, ?_, h3, h5⟩
  · funext i; fin_cases i <;> simp [cornerRepeat, hx, mulVec, dotProduct, Fin.sum_univ_two]
  · funext i
    fin_cases i
    · simp [cornerRepeat, hx, mulVec, dotProduct, Fin.sum_univ_two]
      ring_nf
    · simp [cornerRepeat, hx, mulVec, dotProduct, Fin.sum_univ_two]
  · simp [dotProduct, Fin.sum_univ_two, Complex.ext_iff]
  · have hx' : ¬ p.x % 2 = 0 := by omega
    funext i; fin_cases i <;> simp [cornerRepeat, hx', mulVec, dotProduct, Fin.sum_univ_two]
  · have hx' : ¬ p.x % 2 = 0 := by omega
    funext i
    fin_cases i
    · simp [cornerRepeat, hx', mulVec, dotProduct, Fin.sum_univ_two]
    · simp [cornerRepeat, hx', mulVec, dotProduct, Fin.sum_univ_two]
      ring_nf
  · simp [dotProduct, Fin.sum_univ_two, Complex.ext_iff]
  · simp [Complex.normSq_apply]; norm_num

/-- An inverse of the corner matrix up to a nonzero factor is no multiple of its adjoint. -/
theorem an_inverse_up_to_a_factor_is_no_multiple_of_the_adjoint (p : V3) (U : Matrix (Fin 2) (Fin 2) ℂ) (f : ℂ)
    (hf : f ≠ 0) (hUR : U * cornerRepeat p = f • 1) (c : ℂ) : U ≠ c • (cornerRepeat p)ᴴ := by
  intro hU
  by_cases hc : c = 0
  · rw [hU, hc, zero_smul, Matrix.zero_mul] at hUR
    have h00 := congrFun (congrFun hUR 0) 0
    simp at h00
    exact hf h00.symm
  · exact no_map_is_both_a_multiple_of_the_adjoint_and_an_inverse_up_to_a_factor p U c f hc hU hUR

open Complex in
/-- (b) The tie at every place: its repeat acts on the opposite corners by the corner matrix; that matrix is no
similitude of the weight form; so no map is both a multiple of its adjoint and an inverse of it up to a factor, and
an inverse up to a nonzero factor, as the undoing words of rows 73 and 76 are, is no multiple of the adjoint; and on
each of its two branch lines it is a number of norm squared 160 times the line, one number the other turned by i z
or its conjugate, the two lines not orthogonal under the weight form. -/
theorem the_ties_no_go_at_every_place (p : V3) :
    (∀ J : APFPaper6.TwoWays.Joint2, toC J (0, 0) = 0 → toC J (1, 1) = 0 →
      cornersOf (APFOne.TieEvery.tieRepeatAt p J) = cornerRepeat p *ᵥ cornersOf J) ∧
    (∀ c : ℂ, (cornerRepeat p)ᴴ * cornerRepeat p ≠ c • 1) ∧
    (∀ (U : Matrix (Fin 2) (Fin 2) ℂ) (c d : ℂ), c ≠ 0 → U = c • (cornerRepeat p)ᴴ →
      U * cornerRepeat p ≠ d • 1) ∧
    (∀ (U : Matrix (Fin 2) (Fin 2) ℂ) (f : ℂ), f ≠ 0 → U * cornerRepeat p = f • 1 →
      ∀ c : ℂ, U ≠ c • (cornerRepeat p)ᴴ) ∧
    ((p.x % 2 = 0 →
      cornerRepeat p *ᵥ ![1, 0] = (APFOne.TieEvery.tieSign p * (-12 - 4 * I)) • ![1, 0] ∧
      cornerRepeat p *ᵥ ![-3 + I, 6] = (APFOne.TieEvery.tieSign p * (12 - 4 * I)) • ![-3 + I, 6] ∧
      star ![(1 : ℂ), 0] ⬝ᵥ ![-3 + I, 6] ≠ 0) ∧
    (p.x % 2 = 1 →
      cornerRepeat p *ᵥ ![0, 1] = (APFOne.TieEvery.tieSign p * (12 + 4 * I)) • ![0, 1] ∧
      cornerRepeat p *ᵥ ![6, -3 + I] = (APFOne.TieEvery.tieSign p * (-12 + 4 * I)) • ![6, -3 + I] ∧
      star ![(0 : ℂ), 1] ⬝ᵥ ![6, -3 + I] ≠ 0) ∧
    Complex.normSq (APFOne.TieEvery.tieSign p) = 1 ∧
    Complex.normSq (-12 - 4 * I : ℂ) = 160 ∧ Complex.normSq (12 - 4 * I : ℂ) = 160 ∧
    Complex.normSq (-12 + 4 * I : ℂ) = 160 ∧ Complex.normSq (12 + 4 * I : ℂ) = 160 ∧
    (12 - 4 * I : ℂ) = (I * APFSib.ThreeFourFive.z) * (-12 - 4 * I) ∧
    (12 + 4 * I : ℂ) = (starRingEnd ℂ) (I * APFSib.ThreeFourFive.z) * (-12 + 4 * I)) :=
  ⟨the_tie_repeat_acts_on_the_opposite_corners_by_its_corner_matrix p,
    the_corner_matrix_is_no_similitude p,
    fun U c d hc hU hUR => no_map_is_both_a_multiple_of_the_adjoint_and_an_inverse_up_to_a_factor p U c d hc hU hUR,
    an_inverse_up_to_a_factor_is_no_multiple_of_the_adjoint p,
    the_two_branches_at_every_place p⟩

end APFSib.TieCorners
