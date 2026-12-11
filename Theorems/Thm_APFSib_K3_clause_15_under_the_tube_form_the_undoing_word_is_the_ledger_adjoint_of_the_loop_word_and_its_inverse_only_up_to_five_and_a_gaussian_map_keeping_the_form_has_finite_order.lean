/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_K3_clause_15_under_the_tube_form_the_undoing_word_is_the_ledger_adjoint_of_the_loop_word_and_its_inverse_only_up_to_five_and_a_gaussian_map_keeping_the_form_has_finite_order
title: Amendment D's S4. K3's clause 15 at every place of the world of record under the tube form, against Paper 5's words ("Q2 represents reversal by the ledger adjoint"; the reversible ledger isometry): by either way, the undoing word acts on the joint by the conjugate transpose of the loop word's matrix, so under the weight form it is the loop word's adjoint, and so for the runs; the two make five times the making in either order, not one; the loop word multiplies the weight form by five on the making and is no isometry; and over the Gaussian integers, by which every context of the world acts, a map of the joint that keeps the weight form has a power equal to one
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 18:53 Pacific (relayed in the builder's MSG_108): "Lets pivot to
 buttoning these up - can you formalize this plan with the sib and get to work?" Amendment D (the builder, 18:58),
 its S4 and its §5 item 3. Paper 5's Supplement v7.33, the elementary occupied zipper sector (Z3: "Q2 represents
 reversal by the ledger adjoint") and the theorem "Reversible ledger isometry" (T^sharp = T^-1, so B_A is kept;
 "Forward nonincrease alone would permit a proper contraction"). This seat's clause 14 file (row 65), its one-way
 file (row 57), its S2 file and its clause 8 file. The builder's pass 251 (the context matrices at every place).
status: Theorems about the SUPPLIED world of record under the tube form and the joint of two ways at a place, and
 about matrices over the Gaussian integers. No declared input is used. Nothing is derived from the inputs.
statement: in words. Write S for the matrix that keeps a way's part with the axis, E1 for the first way's making
 on that side, s for the place's sign, L for the first way's matrix of (2 + s i) S and U for its matrix of
 (2 - s i) S.
 1. The adjoint. Run on a joint field with both ways held at the place, the first way's loop word acts on the
    joint by L and its undoing word by U. U is the conjugate transpose of L, so under the weight form U is L's
    adjoint: the weight of U x against y is the weight of x against L y, and so for the runs from any two held
    joints. The same for the second way.
 2. The factor. U L and L U are five times E1, not one; a fifth of U times L is E1, so a fifth of the undoing word
    is the loop word's inverse on the making only; L's conjugate transpose times L is five times E1, so L
    multiplies the weight form by five on the making, and some vector is not kept.
 3. Over the Gaussian integers. Every context of one way at the place acts by a matrix with Gaussian-integer
    entries, and so does each joint of two contexts; the loop and undoing numbers are Gaussian integers. A
    Gaussian integer of norm at most one is nought or a power of i. A matrix over any finite index with
    Gaussian-integer entries whose conjugate transpose undoes it has a power, not nought, equal to one; so a map
    of the joint with Gaussian-integer entries that keeps the weight form has finitely many counts. A Gaussian
    turn of norm one is a power of i, and its fourth power is one. The loop number has norm squared five, and the
    three-four-five turn is not a Gaussian integer.
 4. The theorem of record joins 1 to 3.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K3, or any of its clauses, is discharged. Nothing here is a gauge group or a field.
 Clause 15 holds as Paper 5 words it: the reversed loop represents the ledger adjoint. Paper 5's isometry theorem
 then needs reversal to be the inverse (clause 14), and here it is the inverse only up to five. Part 3 says why the
 five cannot be removed inside the world as typed: an isometry over the Gaussian integers has finite order, while
 clauses 16 to 18 need counts that come near every turn. Whether the ledger form may be read up to a positive
 scale is the author's reading (Amendment D, section 5 item 3). Part 3 types the contexts and the loop and undoing
 words as Gaussian; it does not type every word of the world.
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Theorems.Thm_APFSib_K3_clauses_16_17_19_and_20_for_the_joint_under_the_tube_form_at_every_place_each_ways_loop_word_acts_on_the_joint_by_five_to_the_n_times_its_turn_on_its_making_with_the_axis
import Theorems.Thm_APFSib_K2_clause_7b_under_the_tube_form_at_every_place_and_every_two_places_a_combination_of_the_worlds_own_words_is_record_null_exactly_when_its_matrix_is_nought
import Theorems.Thm_APFSib_clause_14_under_the_tube_form_at_every_place_an_undoing_word_turns_by_the_conjugate_so_with_the_loop_word_it_makes_five_in_either_order_and_every_integer_count_is_a_word

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFOne.TubeForm Matrix Complex APFSib.Place
  APFSib.TubeLoops

namespace APFSib.Clause15

/-- A list of one way's steps that leaves any field held at the place alone, with 2 + b i times the part with the
axis there, acts on the joint, by the first way, by the first way's matrix of (2 + b i) times S. -/
theorem first_on_the_joint_of (p : V3) (l : List OneStep) (b : ℤ)
    (hl : ∀ ψ : V3 → Num4, runThrough tubeFormLinks l ψ =
      onlyAt p (mulBy 2 b (APFPaper6.MarkWorld.partOn true (ψ p))))
    (J : APFPaper6.TwoWays.Joint2) :
    toC (APFOne.TubeJoint.runFirst tubeFormLinks l (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p p) =
      firstM (((2 : ℂ) + (b : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *ᵥ toC J := by
  rw [APFOne.TubeJoint.the_first_ways_word_from_both_ways_at_a_place, if_pos rfl]
  refine APFOne.WithTheLink.toC_first_of (fun v => runThrough tubeFormLinks l (onlyAt p v) p) _ (fun v => ?_) J
  rw [hl]
  simp only [onlyAt, if_true]
  have h := APFSib.JointLoops.cpart_of_n_turns 2 b 1 v
  simp only [Function.iterate_one, pow_one] at h
  push_cast at h
  exact h

/-- The same by the second way. -/
theorem second_on_the_joint_of (p : V3) (l : List OneStep) (b : ℤ)
    (hl : ∀ ψ : V3 → Num4, runThrough tubeFormLinks l ψ =
      onlyAt p (mulBy 2 b (APFPaper6.MarkWorld.partOn true (ψ p))))
    (J : APFPaper6.TwoWays.Joint2) :
    toC (APFOne.TubeJoint.runSecond tubeFormLinks l (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p p) =
      secondM (((2 : ℂ) + (b : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *ᵥ toC J := by
  have h := APFOne.TubeJoint.both_ways_words_from_both_ways_at_a_place tubeFormLinks [] l p J
  rw [show APFOne.TubeJoint.runFirst tubeFormLinks [] (APFPaper6.TwoWaysGrid.onlyAtJ p p J) =
    APFPaper6.TwoWaysGrid.onlyAtJ p p J from rfl] at h
  have e : APFPaper6.TwoWaysGrid.swapJ (runThrough tubeFormLinks [] (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).1) p,
      runThrough tubeFormLinks [] (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).2) p) = J := by
    show APFPaper6.TwoWaysGrid.swapJ (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).1 p,
      onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).2 p) = J
    simp only [onlyAt, if_true, Prod.mk.eta, APFSib.Links.swapJ_swapJ]
  rw [h, e]
  refine APFOne.WithTheLink.toC_second_of (fun v => runThrough tubeFormLinks l (onlyAt p v) p) _ (fun v => ?_) J
  rw [hl]
  simp only [onlyAt, if_true]
  have h := APFSib.JointLoops.cpart_of_n_turns 2 b 1 v
  simp only [Function.iterate_one, pow_one] at h
  push_cast at h
  exact h

/-- The weight form moves a matrix's conjugate transpose from one side to the other. -/
theorem wform_conjTranspose (M : Matrix Ix Ix ℂ) (x y : Ix → ℂ) : wform (Mᴴ *ᵥ x) y = wform x (M *ᵥ y) := by
  unfold wform
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]

theorem firstM_conjTranspose (A : Matrix (Fin 2) (Fin 2) ℂ) : (firstM A)ᴴ = firstM Aᴴ := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [Matrix.conjTranspose_apply, firstM, Matrix.of_apply, star_mul', Matrix.one_apply]
  by_cases h : i2 = j2
  · subst h; simp
  · simp [h, Ne.symm h]

theorem secondM_conjTranspose (A : Matrix (Fin 2) (Fin 2) ℂ) : (secondM A)ᴴ = secondM Aᴴ := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [Matrix.conjTranspose_apply, secondM, Matrix.of_apply, star_mul', Matrix.one_apply]
  by_cases h : i1 = j1
  · subst h; simp
  · simp [h, Ne.symm h]

theorem turn_conjTranspose (c : ℂ) :
    (c • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ))ᴴ = (starRingEnd ℂ) c • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) := by
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_single, star_one]
  rfl

theorem conj_two_plus (b : ℤ) : (starRingEnd ℂ) ((2 : ℂ) + (b : ℂ) * I) = (2 : ℂ) + ((-b : ℤ) : ℂ) * I := by
  simp [map_add, map_mul, Complex.conj_I, map_ofNat]

theorem makingE_conjTranspose : (makingM true true)ᴴ = makingM true true := by
  show (firstM (single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)))ᴴ = firstM (single (0 : Fin 2) (0 : Fin 2) (1 : ℂ))
  rw [firstM_conjTranspose, Matrix.conjTranspose_single, star_one]

theorem makingE_mul_self : makingM true true * makingM true true = makingM true true := by
  show firstM (single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) * firstM (single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) =
    firstM (single (0 : Fin 2) (0 : Fin 2) (1 : ℂ))
  rw [← APFSib.Place.firstM_mul, Matrix.single_mul_single_same, mul_one]

theorem wform_sub_right (u a b : Ix → ℂ) : wform u (a - b) = wform u a - wform u b := by
  unfold wform
  rw [dotProduct_sub, Complex.sub_re]

open Complex in
/-- Clause 15 at every place under the tube form, the first way: the loop word and the undoing word, run on a joint
field with both ways held at the place, act on the joint by L and U; U is the conjugate transpose of L, so under the
weight form U is L's adjoint; and so for the runs themselves. -/
theorem k3s_clause_15_at_every_place_the_undoing_word_represents_the_ledger_adjoint_of_the_loop_word (p : V3) :
    let L := firstM (((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ))
    let U := firstM (((2 : ℂ) + ((-turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ))
    (∀ J : APFPaper6.TwoWays.Joint2,
      toC (APFOne.TubeJoint.runFirst tubeFormLinks (wordAt p) (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p p) =
        L *ᵥ toC J) ∧
    (∀ J : APFPaper6.TwoWays.Joint2,
      toC (APFOne.TubeJoint.runFirst tubeFormLinks (APFSib.TubeUndo.undoAt p) (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p p) =
        U *ᵥ toC J) ∧
    U = Lᴴ ∧
    (∀ x y : Ix → ℂ, wform (U *ᵥ x) y = wform x (L *ᵥ y)) ∧
    (∀ J J' : APFPaper6.TwoWays.Joint2,
      wform (toC (APFOne.TubeJoint.runFirst tubeFormLinks (APFSib.TubeUndo.undoAt p)
          (APFPaper6.TwoWaysGrid.onlyAtJ p p J') p p)) (toC J) =
        wform (toC J') (toC (APFOne.TubeJoint.runFirst tubeFormLinks (wordAt p)
          (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p p))) := by
  intro L U
  have hL := first_on_the_joint_of p (wordAt p) (turnSign p)
    (at_every_place_under_the_tube_form_its_loop_word_multiplies_the_part_with_the_axis_by_two_plus_or_minus_i p)
  have hU := first_on_the_joint_of p (APFSib.TubeUndo.undoAt p) (-turnSign p)
    (APFSib.TubeUndo.at_every_place_under_the_tube_form_its_undoing_word_multiplies_the_part_with_the_axis_by_two_minus_or_plus_i p)
  have hUL : U = Lᴴ := by
    show _ = (firstM _)ᴴ
    rw [firstM_conjTranspose, turn_conjTranspose, conj_two_plus]
  have hadj : ∀ x y : Ix → ℂ, wform (U *ᵥ x) y = wform x (L *ᵥ y) := fun x y => by
    rw [hUL, wform_conjTranspose]
  exact ⟨hL, hU, hUL, hadj, fun J J' => by rw [hL, hU, hadj]⟩

open Complex in
/-- The same for the second way. -/
theorem k3s_clause_15_at_every_place_for_the_second_way (p : V3) :
    let L := secondM (((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ))
    let U := secondM (((2 : ℂ) + ((-turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ))
    (∀ J : APFPaper6.TwoWays.Joint2,
      toC (APFOne.TubeJoint.runSecond tubeFormLinks (wordAt p) (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p p) =
        L *ᵥ toC J) ∧
    (∀ J : APFPaper6.TwoWays.Joint2,
      toC (APFOne.TubeJoint.runSecond tubeFormLinks (APFSib.TubeUndo.undoAt p) (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p p) =
        U *ᵥ toC J) ∧
    U = Lᴴ ∧
    (∀ x y : Ix → ℂ, wform (U *ᵥ x) y = wform x (L *ᵥ y)) := by
  intro L U
  have hL := second_on_the_joint_of p (wordAt p) (turnSign p)
    (at_every_place_under_the_tube_form_its_loop_word_multiplies_the_part_with_the_axis_by_two_plus_or_minus_i p)
  have hU := second_on_the_joint_of p (APFSib.TubeUndo.undoAt p) (-turnSign p)
    (APFSib.TubeUndo.at_every_place_under_the_tube_form_its_undoing_word_multiplies_the_part_with_the_axis_by_two_minus_or_plus_i p)
  have hUL : U = Lᴴ := by
    show _ = (secondM _)ᴴ
    rw [secondM_conjTranspose, turn_conjTranspose, conj_two_plus]
  exact ⟨hL, hU, hUL, fun x y => by rw [hUL, wform_conjTranspose]⟩

open Complex in
/-- The factor: the undoing word after the loop word, or before it, acts on the joint by five times the first
way's making on the side with the axis, not by one; a fifth of the undoing word is the loop word's inverse on that
making; the loop word multiplies the weight form by five on the making, so it is not an isometry. -/
theorem the_factor_between_the_loop_word_and_its_adjoint_is_five_on_the_making (p : V3) :
    let L := firstM (((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ))
    let U := firstM (((2 : ℂ) + ((-turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ))
    U * L = (5 : ℂ) • makingM true true ∧ L * U = (5 : ℂ) • makingM true true ∧ U * L ≠ 1 ∧
      ((1 / 5 : ℂ) • U) * L = makingM true true ∧ Lᴴ * L = (5 : ℂ) • makingM true true ∧
      (∀ x y : Ix → ℂ, wform (L *ᵥ x) (L *ᵥ y) = 5 * wform (makingM true true *ᵥ x) (makingM true true *ᵥ y)) ∧
      (∃ x : Ix → ℂ, wform (L *ᵥ x) (L *ᵥ x) ≠ wform x x) := by
  intro L U
  have h5 := (APFSib.TubeUndo.the_undoing_number_is_the_adjoint_of_the_loop_number p 0 0).2
  have h5' : ((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) * ((2 : ℂ) + ((-turnSign p : ℤ) : ℂ) * I) = 5 := by
    rw [mul_comm]; exact h5
  have hUL : U * L = (5 : ℂ) • makingM true true := by
    show firstM _ * firstM _ = _
    rw [← APFSib.Place.firstM_mul, smul_mul_smul_comm, Matrix.single_mul_single_same, mul_one, h5,
      APFSib.JointLoops.firstM_turn]
  have hLU : L * U = (5 : ℂ) • makingM true true := by
    show firstM _ * firstM _ = _
    rw [← APFSib.Place.firstM_mul, smul_mul_smul_comm, Matrix.single_mul_single_same, mul_one, h5',
      APFSib.JointLoops.firstM_turn]
  have hUL' : U = Lᴴ := (k3s_clause_15_at_every_place_the_undoing_word_represents_the_ledger_adjoint_of_the_loop_word
    p).2.2.1
  have hLL : Lᴴ * L = (5 : ℂ) • makingM true true := by rw [← hUL']; exact hUL
  have hE : ∀ x y : Ix → ℂ, wform (makingM true true *ᵥ x) (makingM true true *ᵥ y) =
      wform x (makingM true true *ᵥ y) := fun x y => by
    calc wform (makingM true true *ᵥ x) (makingM true true *ᵥ y) =
        wform ((makingM true true)ᴴ *ᵥ x) (makingM true true *ᵥ y) := by rw [makingE_conjTranspose]
      _ = wform x (makingM true true *ᵥ (makingM true true *ᵥ y)) := wform_conjTranspose _ _ _
      _ = wform x (makingM true true *ᵥ y) := by rw [Matrix.mulVec_mulVec, makingE_mul_self]
  have hform : ∀ x y : Ix → ℂ, wform (L *ᵥ x) (L *ᵥ y) =
      5 * wform (makingM true true *ᵥ x) (makingM true true *ᵥ y) := fun x y => by
    rw [hE, show L = (Lᴴ)ᴴ from (Matrix.conjTranspose_conjTranspose L).symm, wform_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec, hLL, Matrix.smul_mulVec]
    unfold wform
    rw [dotProduct_smul, smul_eq_mul]
    simp [Complex.mul_re]
  refine ⟨hUL, hLU, fun h => ?_, ?_, hLL, hform, ?_⟩
  · have h1 := congrFun (congrFun h ((1 : Fin 2), (0 : Fin 2))) ((1 : Fin 2), (0 : Fin 2))
    rw [hUL] at h1
    simp [makingM, firstM, sideM, ix, single, Matrix.one_apply] at h1
  · rw [smul_mul_assoc, hUL, smul_smul]
    norm_num
  · refine ⟨Pi.single ((0 : Fin 2), (0 : Fin 2)) 1, ?_⟩
    rw [hform]
    have e : makingM true true *ᵥ Pi.single ((0 : Fin 2), (0 : Fin 2)) 1 = Pi.single ((0 : Fin 2), (0 : Fin 2)) 1 := by
      ext ⟨i1, i2⟩
      simp only [makingM, firstM, sideM, ix, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two]
      fin_cases i1 <;> fin_cases i2 <;> simp [single, Matrix.one_apply]
    rw [e]
    have w1 : wform (Pi.single ((0 : Fin 2), (0 : Fin 2)) 1) (Pi.single ((0 : Fin 2), (0 : Fin 2)) 1) = 1 := by
      unfold wform
      simp [dotProduct, Pi.single_apply]
    rw [w1]
    norm_num

/-- A Gaussian integer of norm at most one is nought or a power of i. -/
theorem a_gaussian_integer_of_norm_at_most_one (x : GaussianInt) (h : Complex.normSq (x : ℂ) ≤ 1) :
    (x : ℂ) = 0 ∨ (x : ℂ) = 1 ∨ (x : ℂ) = -1 ∨ (x : ℂ) = I ∨ (x : ℂ) = -I := by
  obtain ⟨a, b⟩ := x
  rw [GaussianInt.toComplex_def'] at h ⊢
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_intCast, Complex.normSq_add_mul_I] at h
  have hz : a ^ 2 + b ^ 2 ≤ 1 := by exact_mod_cast h
  have ha1 : -1 ≤ a := by nlinarith
  have ha2 : a ≤ 1 := by nlinarith
  have hb1 : -1 ≤ b := by nlinarith
  have hb2 : b ≤ 1 := by nlinarith
  interval_cases a <;> interval_cases b <;> first | omega | simp

/-- Every entry of a matrix that keeps the form has norm at most one. -/
theorem entries_of_a_matrix_that_keeps_the_form_are_small {n : Type} [Fintype n] [DecidableEq n]
    (N : Matrix n n ℂ) (hN : Nᴴ * N = 1) (i j : n) : Complex.normSq (N i j) ≤ 1 := by
  have h := congrFun (congrFun hN j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have hs : ∑ l, (Complex.normSq (N l j) : ℂ) = 1 := by
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
    rfl
  have hs' : ∑ l, Complex.normSq (N l j) = 1 := by exact_mod_cast hs
  rw [← hs']
  exact Finset.single_le_sum (fun l _ => Complex.normSq_nonneg (N l j)) (Finset.mem_univ i)

/-- A matrix with Gaussian-integer entries that keeps the form has a power, not nought, equal to one; so its
counts are finitely many. -/
theorem a_gaussian_matrix_that_keeps_the_form_has_a_power_equal_to_one {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hG : ∀ i j, M i j ∈ GaussianInt.toComplex.range) (hU : Mᴴ * M = 1) :
    ∃ k : ℕ, 0 < k ∧ M ^ k = 1 := by
  have hpowU : ∀ k : ℕ, (M ^ k)ᴴ * M ^ k = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc Mᴴ, ← Matrix.mul_assoc (M ^ k)ᴴ, ih, Matrix.one_mul, hU]
  have hcancel : ∀ (k : ℕ) (X Y : Matrix n n ℂ), M ^ k * X = M ^ k * Y → X = Y := fun k X Y h => by
    have h' := congrArg (fun Z => (M ^ k)ᴴ * Z) h
    simp only [← Matrix.mul_assoc, hpowU k, Matrix.one_mul] at h'
    exact h'
  have hpowG : ∀ k : ℕ, ∀ i j, (M ^ k) i j ∈ GaussianInt.toComplex.range := by
    intro k
    induction k with
    | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply]
      split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (ih i l) (hG l j)
  have hin : ∀ k i j, (M ^ k) i j ∈ ({0, 1, -1, I, -I} : Set ℂ) := by
    intro k i j
    obtain ⟨x, hx⟩ := hpowG k i j
    have h := a_gaussian_integer_of_norm_at_most_one x
      (by rw [hx]; exact entries_of_a_matrix_that_keeps_the_form_are_small _ (hpowU k) i j)
    rw [hx] at h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact h
  let g : ℕ → (n → n → ↥({0, 1, -1, I, -I} : Set ℂ)) := fun k i j => ⟨(M ^ k) i j, hin k i j⟩
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite g
  have hM : M ^ a = M ^ b := by
    ext i j
    exact congrArg Subtype.val (congrFun (congrFun he i) j)
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · refine ⟨b - a, Nat.sub_pos_of_lt h, ?_⟩
    apply hcancel a
    rw [← pow_add, Nat.add_sub_cancel' h.le, mul_one, hM]
  · refine ⟨a - b, Nat.sub_pos_of_lt h, ?_⟩
    apply hcancel b
    rw [← pow_add, Nat.add_sub_cancel' h.le, mul_one, hM]

/-- A map of the joint that keeps the weight form keeps the form exactly: its conjugate transpose undoes it. -/
theorem a_map_of_the_joint_that_keeps_the_weight_form_is_undone_by_its_conjugate_transpose (M : Matrix Ix Ix ℂ)
    (h : ∀ x y : Ix → ℂ, wform (M *ᵥ x) (M *ᵥ y) = wform x y) : Mᴴ * M = 1 := by
  have h0 : Mᴴ * M - 1 = 0 := APFSib.Place.the_two_ended_score_separates_maps_of_the_joint _ fun J J' => by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, wform_sub_right, ← Matrix.mulVec_mulVec]
    have e : wform (toC J') (Mᴴ *ᵥ (M *ᵥ toC J)) = wform (M *ᵥ toC J') (M *ᵥ toC J) := by
      rw [← wform_conjTranspose, Matrix.conjTranspose_conjTranspose]
    rw [e, h, sub_self]
  exact sub_eq_zero.1 h0

theorem cpart_entries_are_gaussian (q : Num4) (i : Fin 2) : cpart q i ∈ GaussianInt.toComplex.range := by
  fin_cases i
  · exact ⟨⟨q.r, q.x⟩, by rw [GaussianInt.toComplex_def']; apply Complex.ext <;> simp [cpart]⟩
  · exact ⟨⟨q.y, q.z⟩, by rw [GaussianInt.toComplex_def']; apply Complex.ext <;> simp [cpart]⟩

/-- The matrix by which any map of one way's numbers acts has Gaussian-integer entries. -/
theorem the_matrix_of_a_map_of_one_ways_numbers_has_gaussian_entries (f : Num4 → Num4)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (hf : ∀ v, cpart (f v) = A *ᵥ cpart v) (i j : Fin 2) :
    A i j ∈ GaussianInt.toComplex.range := by
  fin_cases j
  · have h := congrFun (hf ⟨1, 0, 0, 0⟩) i
    have e : (A *ᵥ cpart ⟨1, 0, 0, 0⟩) i = A i 0 := by
      simp only [mulVec, dotProduct, Fin.sum_univ_two, cpart, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show ((⟨((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ)) = 1 by apply Complex.ext <;> simp,
        show ((⟨((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ)) = 0 by apply Complex.ext <;> simp]
      ring
    rw [e] at h
    rw [show ((fun i => i) ⟨0, by norm_num⟩ : Fin 2) = 0 from rfl, ← h]
    exact cpart_entries_are_gaussian _ i
  · have h := congrFun (hf ⟨0, 0, 1, 0⟩) i
    have e : (A *ᵥ cpart ⟨0, 0, 1, 0⟩) i = A i 1 := by
      simp only [mulVec, dotProduct, Fin.sum_univ_two, cpart, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show ((⟨((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ)) = 1 by apply Complex.ext <;> simp,
        show ((⟨((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ)) = 0 by apply Complex.ext <;> simp]
      ring
    rw [e] at h
    rw [show ((fun i => i) ⟨1, by norm_num⟩ : Fin 2) = 1 from rfl, ← h]
    exact cpart_entries_are_gaussian _ i

theorem firstM_gaussian (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : ∀ i j, A i j ∈ GaussianInt.toComplex.range)
    (i j : Ix) : firstM A i j ∈ GaussianInt.toComplex.range := by
  simp only [firstM, Matrix.of_apply, Matrix.one_apply]
  split_ifs
  · rw [mul_one]; exact hA _ _
  · rw [mul_zero]; exact Subring.zero_mem _

theorem secondM_gaussian (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : ∀ i j, A i j ∈ GaussianInt.toComplex.range)
    (i j : Ix) : secondM A i j ∈ GaussianInt.toComplex.range := by
  simp only [secondM, Matrix.of_apply, Matrix.one_apply]
  split_ifs
  · rw [one_mul]; exact hA _ _
  · rw [zero_mul]; exact Subring.zero_mem _

theorem product_gaussian {n : Type} [Fintype n] (A B : Matrix n n ℂ) (hA : ∀ i j, A i j ∈ GaussianInt.toComplex.range)
    (hB : ∀ i j, B i j ∈ GaussianInt.toComplex.range) (i j : n) : (A * B) i j ∈ GaussianInt.toComplex.range := by
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (hA i l) (hB l j)

/-- Every context of one way at every place acts by a matrix with Gaussian-integer entries, and so does each of
both ways' context matrices on the joint, and the second's after the first's. -/
theorem at_every_place_every_context_acts_by_a_gaussian_matrix (p : V3) (c d : Fin 4) :
    (∀ i j, APFOne.TubeJoint.ctxMatAt p c i j ∈ GaussianInt.toComplex.range) ∧
    (∀ i j : Ix, (secondM (APFOne.TubeJoint.ctxMatAt p d) * firstM (APFOne.TubeJoint.ctxMatAt p c)) i j ∈
      GaussianInt.toComplex.range) := by
  have h : ∀ e : Fin 4, ∀ i j, APFOne.TubeJoint.ctxMatAt p e i j ∈ GaussianInt.toComplex.range := fun e =>
    the_matrix_of_a_map_of_one_ways_numbers_has_gaussian_entries
      (fun v => runThrough tubeFormLinks (APFOne.TubeJoint.wordsAt p e) (onlyAt p v) p) _
      (APFOne.TubeJoint.at_every_place_under_the_tube_form_each_context_of_one_way_acts_by_its_matrix p e)
  exact ⟨h c, product_gaussian _ _ (secondM_gaussian _ (h d)) (firstM_gaussian _ (h c))⟩

theorem the_loop_and_undoing_numbers_are_gaussian (b : ℤ) :
    ∀ i j, (((2 : ℂ) + (b : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) i j ∈ GaussianInt.toComplex.range := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul]
  refine Subring.mul_mem _ ⟨⟨2, b⟩, by rw [GaussianInt.toComplex_def']; push_cast; ring⟩ ?_
  simp only [single, Matrix.of_apply]
  split_ifs
  · exact Subring.one_mem _
  · exact Subring.zero_mem _

/-- A Gaussian integer of norm one is a power of i, and its fourth power is one. -/
theorem a_gaussian_turn_of_norm_one_is_a_power_of_i (c : ℂ) (hc : c ∈ GaussianInt.toComplex.range)
    (h : Complex.normSq c = 1) : (c = 1 ∨ c = -1 ∨ c = I ∨ c = -I) ∧ c ^ 4 = 1 := by
  obtain ⟨x, rfl⟩ := hc
  have h0 := a_gaussian_integer_of_norm_at_most_one x h.le
  have hne : (x : ℂ) ≠ 0 := fun h' => by rw [h', map_zero] at h; norm_num at h
  rcases h0 with h0 | h0 | h0 | h0 | h0
  · exact absurd h0 hne
  all_goals refine ⟨by simp [h0], ?_⟩
  all_goals rw [h0]
  · norm_num
  · norm_num
  · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
  · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_sq, Complex.I_sq]; norm_num

/-- The three-four-five turn is not a Gaussian integer. -/
theorem the_three_four_five_turn_is_not_a_gaussian_integer :
    APFSib.ThreeFourFive.z ∉ GaussianInt.toComplex.range := by
  rintro ⟨x, hx⟩
  have h := GaussianInt.intCast_re x
  rw [hx] at h
  have hz : APFSib.ThreeFourFive.z.re = 3 / 5 := by simp [APFSib.ThreeFourFive.z]
  rw [hz] at h
  have h5 : (5 : ℝ) * (x.re : ℝ) = 3 := by rw [h]; norm_num
  have h5' : 5 * x.re = 3 := by exact_mod_cast h5
  omega

theorem the_loop_number_has_norm_squared_five (p : V3) :
    Complex.normSq ((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) = 5 := by
  rcases turnSign_cases p with h | h <;> rw [h] <;> simp [Complex.normSq_apply] <;> norm_num

open Complex in
/-- Amendment D's S4: K3's clause 15 at every place under the tube form, against Paper 5's words. The undoing word
represents the ledger adjoint of the loop word, by either way, on the joint and for the runs; the factor between
the two in either order is five on the making, so reversal is the inverse only up to five and the loop word
multiplies the weight form by five on the making; every context of the world acts by a Gaussian-integer matrix,
and a Gaussian-integer map of the joint that keeps the weight form has a power equal to one, a Gaussian-integer
turn of norm one is a power of i, the loop number has norm squared five, and the three-four-five turn is not a
Gaussian integer. -/
theorem k3s_clause_15_at_every_place_under_the_tube_form (p : V3) :
    -- the first way: the runs, the adjoint, and the runs' adjoint identity
    ((∀ J : APFPaper6.TwoWays.Joint2,
      toC (APFOne.TubeJoint.runFirst tubeFormLinks (wordAt p) (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p p) =
        firstM (((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *ᵥ toC J) ∧
    (∀ J : APFPaper6.TwoWays.Joint2,
      toC (APFOne.TubeJoint.runFirst tubeFormLinks (APFSib.TubeUndo.undoAt p) (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p p) =
        firstM (((2 : ℂ) + ((-turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *ᵥ toC J) ∧
    firstM (((2 : ℂ) + ((-turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) = (firstM (((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)))ᴴ ∧
    (∀ x y : Ix → ℂ, wform (firstM (((2 : ℂ) + ((-turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *ᵥ x) y = wform x (firstM (((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *ᵥ y)) ∧
    (∀ J J' : APFPaper6.TwoWays.Joint2,
      wform (toC (APFOne.TubeJoint.runFirst tubeFormLinks (APFSib.TubeUndo.undoAt p)
          (APFPaper6.TwoWaysGrid.onlyAtJ p p J') p p)) (toC J) =
        wform (toC J') (toC (APFOne.TubeJoint.runFirst tubeFormLinks (wordAt p)
          (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p p)))) ∧
    -- the second way
    ((∀ J : APFPaper6.TwoWays.Joint2,
      toC (APFOne.TubeJoint.runSecond tubeFormLinks (wordAt p) (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p p) =
        secondM (((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *ᵥ toC J) ∧
    (∀ J : APFPaper6.TwoWays.Joint2,
      toC (APFOne.TubeJoint.runSecond tubeFormLinks (APFSib.TubeUndo.undoAt p) (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p p) =
        secondM (((2 : ℂ) + ((-turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *ᵥ toC J) ∧
    secondM (((2 : ℂ) + ((-turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) = (secondM (((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)))ᴴ ∧
    (∀ x y : Ix → ℂ, wform (secondM (((2 : ℂ) + ((-turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *ᵥ x) y = wform x (secondM (((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *ᵥ y))) ∧
    -- the factor
    (firstM (((2 : ℂ) + ((-turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) * firstM (((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) = (5 : ℂ) • makingM true true ∧ firstM (((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) * firstM (((2 : ℂ) + ((-turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) = (5 : ℂ) • makingM true true ∧
      firstM (((2 : ℂ) + ((-turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) * firstM (((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) ≠ 1 ∧ ((1 / 5 : ℂ) • firstM (((2 : ℂ) + ((-turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ))) * firstM (((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) = makingM true true ∧
      (firstM (((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)))ᴴ * firstM (((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) = (5 : ℂ) • makingM true true ∧
      (∀ x y : Ix → ℂ, wform (firstM (((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *ᵥ x) (firstM (((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *ᵥ y) =
        5 * wform (makingM true true *ᵥ x) (makingM true true *ᵥ y)) ∧
      (∃ x : Ix → ℂ, wform (firstM (((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *ᵥ x) (firstM (((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *ᵥ x) ≠ wform x x)) ∧
    -- over the Gaussian integers
    (∀ c d : Fin 4, (∀ i j, APFOne.TubeJoint.ctxMatAt p c i j ∈ GaussianInt.toComplex.range) ∧
      (∀ i j : Ix, (secondM (APFOne.TubeJoint.ctxMatAt p d) * firstM (APFOne.TubeJoint.ctxMatAt p c)) i j ∈
        GaussianInt.toComplex.range)) ∧
    (∀ (b : ℤ) (i j : Fin 2),
      (((2 : ℂ) + (b : ℂ) * I) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) i j ∈ GaussianInt.toComplex.range) ∧
    (∀ M : Matrix Ix Ix ℂ, (∀ i j, M i j ∈ GaussianInt.toComplex.range) →
      (∀ x y : Ix → ℂ, wform (M *ᵥ x) (M *ᵥ y) = wform x y) → ∃ k : ℕ, 0 < k ∧ M ^ k = 1) ∧
    (∀ c : ℂ, c ∈ GaussianInt.toComplex.range → Complex.normSq c = 1 →
      (c = 1 ∨ c = -1 ∨ c = I ∨ c = -I) ∧ c ^ 4 = 1) ∧
    Complex.normSq ((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) = 5 ∧
    APFSib.ThreeFourFive.z ∉ GaussianInt.toComplex.range :=
  ⟨k3s_clause_15_at_every_place_the_undoing_word_represents_the_ledger_adjoint_of_the_loop_word p,
    k3s_clause_15_at_every_place_for_the_second_way p,
    the_factor_between_the_loop_word_and_its_adjoint_is_five_on_the_making p,
    at_every_place_every_context_acts_by_a_gaussian_matrix p,
    the_loop_and_undoing_numbers_are_gaussian,
    fun M hG h => a_gaussian_matrix_that_keeps_the_form_has_a_power_equal_to_one M hG
      (a_map_of_the_joint_that_keeps_the_weight_form_is_undone_by_its_conjugate_transpose M h),
    a_gaussian_turn_of_norm_one_is_a_power_of_i,
    the_loop_number_has_norm_squared_five p,
    the_three_four_five_turn_is_not_a_gaussian_integer⟩

end APFSib.Clause15
