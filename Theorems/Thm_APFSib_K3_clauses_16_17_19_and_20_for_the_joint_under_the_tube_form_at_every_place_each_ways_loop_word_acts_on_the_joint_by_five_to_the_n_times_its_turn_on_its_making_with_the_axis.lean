/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_K3_clauses_16_17_19_and_20_for_the_joint_under_the_tube_form_at_every_place_each_ways_loop_word_acts_on_the_joint_by_five_to_the_n_times_its_turn_on_its_making_with_the_axis
title: Amendment D's S2. K3's clauses 16, 17, 19 and 20 for the joint at every place of the world of record under the tube form: each way's loop word, run on a joint field with both ways held at the place, acts on the joint by 2 + sign times i, to the count, times that way's making on the side with the axis; twice n times over, by five to the n times the n-th count of the place's turn; so near the identity, and near every rotation, some count acts as wanted, distinct counts act differently, the quarter turn is the world's own and is reversed by nothing, and the joint's turns commute
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 18:53 Pacific (relayed in the builder's MSG_108): "Lets pivot to
 buttoning these up - can you formalize this plan with the sib and get to work?" Amendment D (the builder, 18:58),
 its S2. This seat's one-way file at the tube form (row 57). The builder's pass 251 (a word of one way run on a
 joint field with both ways at a place is read off that way's columns), its file of one link (toC_first_of,
 toC_second_of), and pass 258 (row 71: the quarter turn is in the real algebra of the world's own words). This
 seat's clause 21 file (only nought anticommutes with the quarter turn).
status: Theorems about the SUPPLIED world of record under the tube form and the joint of two ways at a place. No
 declared input is used. Nothing is derived from the inputs.
statement: in words. Write S for the matrix that keeps a way's part with the axis, E1 and E2 for the first and
 the second way's makings on the side with the axis (the first way's S and the second's), s for the place's sign
 (minus one where its first two coordinates have the same parity, one where they differ) and u for its turn (the
 three-four-five turn where s is one, its conjugate where s is minus one).
 1. A place's loop word, run one or more times over on any field, leaves the field held at the place alone, with
    2 + s i to the count times the part with the axis there, and nought for the other part.
 2. So the first way's loop word, one or more times over, run on a joint field with both ways held at the place,
    acts on the joint at the place by the first way's matrix (2 + s i) to the count times S; the second way's by
    the second way's matrix of the same; and both, the second after the first, by their product.
 3. Twice n times over, with n at least one, each way's word acts by five to the n times u to the n times its
    making, and both together by the product of the two turns times E2 E1.
 4. Clause 16 for the joint: for every fineness up to one some count n, not nought, has u to the n equal to
    exp(t i) with t not nought and smaller in size than the fineness; each way's word twice n times over acts on
    the joint by five to the n times exp(t i) times its making; and exp(t i) times a making is the making plus t
    times the quarter turn on it, up to t squared in every entry. Distinct counts give distinct matrices.
 5. Clause 17 for the joint, in matrix form: for every rotation and every fineness some count n, not nought, has
    every entry of u to the n times a making nearer the rotation times that making than the fineness, and each
    way's word twice n times over acts by five to the n times u to the n times its making.
 6. Clause 19 for the joint: the quarter turn is in the real algebra of the world's words at the place, it
    commutes with every map of the joint, and only nought anticommutes with it.
 7. Clause 20 for the joint: the joint's turns (the second way's turn after the first's) commute with each other,
    each way's turn commutes with the other's, and each way's first-order generator, the quarter turn on its
    making, commutes with every joint turn.
 8. The theorem of record joins 3 to 7.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K3, or any of its clauses, is discharged. Nothing here is a gauge group or a field.
 At the joint the quarter turn is the scalar i, so 6 is immediate once it is the world's own (row 71); 7 holds
 because the turns are complex multiples of commuting makings. The joint adds to row 57 the runs on joint fields
 (1 to 3); the turn on the joint is still one way's turn, on that way's making. Two places are not typed here.
-/
import Theorems.Thm_APFSib_under_the_tube_form_at_every_place_a_loop_word_turns_the_part_with_the_axis_by_two_plus_or_minus_i_so_clauses_16_to_20_and_J_hold_at_every_place_for_one_way
import Theorems.Thm_APFOne_under_the_tube_form_at_every_place_the_record_weights_of_one_way_and_the_joint_are_the_single_links_so_K2s_clauses_4_6_7a_8_10_and_12_hold_at_every_place
import Theorems.Thm_APFSib_clause_21_by_math_under_the_tube_form_the_actions_generate_every_complex_map_so_the_quarter_turn_is_central_and_the_algebra_is_one_complex_block_with_no_import_needed
import Theorems.Thm_APFOne_under_the_tube_form_the_common_quarter_turn_comes_from_six_ticks_read_back_to_either_side_so_clauses_4_and_21_hold_from_the_worlds_own_words

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFOne.TubeForm Matrix Complex APFSib.Place
  APFSib.TubeLoops

namespace APFSib.JointLoops

theorem wordPowAt_succ (p : V3) (n : ℕ) : wordPowAt p (n + 1) = wordAt p ++ wordPowAt p n := by
  simp [wordPowAt, List.replicate_succ, List.flatten_cons]

/-- A place's loop word, one or more times over, run on any field. -/
theorem the_loop_word_n_plus_one_times_over (p : V3) (n : ℕ) (ψ : V3 → Num4) :
    runThrough tubeFormLinks (wordPowAt p (n + 1)) ψ =
      onlyAt p ((mulBy 2 (turnSign p))^[n + 1] (APFPaper6.MarkWorld.partOn true (ψ p))) := by
  induction n generalizing ψ with
  | zero =>
    rw [show wordPowAt p (0 + 1) = wordAt p by simp [wordPowAt]]
    exact at_every_place_under_the_tube_form_its_loop_word_multiplies_the_part_with_the_axis_by_two_plus_or_minus_i p ψ
  | succ n ih =>
    rw [wordPowAt_succ, APFSib.Holonomy.runThrough_append,
      at_every_place_under_the_tube_form_its_loop_word_multiplies_the_part_with_the_axis_by_two_plus_or_minus_i, ih]
    have h0 : onlyAt p (mulBy 2 (turnSign p) (APFPaper6.MarkWorld.partOn true (ψ p))) p =
        mulBy 2 (turnSign p) (APFPaper6.MarkWorld.partOn true (ψ p)) := by simp [onlyAt]
    rw [h0, partOn_true_mulBy_partOn_true]
    simp only [Function.iterate_succ_apply]

/-- The two parts after n turns of the part with the axis, as a matrix. -/
theorem cpart_of_n_turns (a b : ℤ) (k : ℕ) (v : Num4) :
    cpart ((mulBy a b)^[k] (APFPaper6.MarkWorld.partOn true v)) =
      ((((a : ℂ) + (b : ℂ) * I) ^ k) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *ᵥ cpart v := by
  funext i
  fin_cases i
  · show cpart ((mulBy a b)^[k] (APFPaper6.MarkWorld.partOn true v)) 0 = _
    rw [the_first_part_after_n_times_mulBy]
    simp [mulVec, dotProduct, Fin.sum_univ_two, cpart, APFPaper6.MarkWorld.partOn]
  · rw [← partOn_true_iterate_mulBy a b k v]
    simp [mulVec, dotProduct, cpart, APFPaper6.MarkWorld.partOn, Complex.ext_iff]

/-- The first way's loop word, one or more times over, from both ways held at the place, acts on the joint. -/
theorem the_first_ways_loop_word_n_plus_one_times_over_on_the_joint (p : V3) (n : ℕ) (J : APFPaper6.TwoWays.Joint2) :
    toC (APFOne.TubeJoint.runFirst tubeFormLinks (wordPowAt p (n + 1)) (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p p) =
      firstM ((((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) ^ (n + 1)) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *ᵥ toC J := by
  rw [APFOne.TubeJoint.the_first_ways_word_from_both_ways_at_a_place, if_pos rfl]
  refine APFOne.WithTheLink.toC_first_of (fun v => runThrough tubeFormLinks (wordPowAt p (n + 1)) (onlyAt p v) p) _
    (fun v => ?_) J
  rw [the_loop_word_n_plus_one_times_over]
  simp only [onlyAt, if_true]
  have h := cpart_of_n_turns 2 (turnSign p) (n + 1) v
  push_cast at h
  exact h

/-- The second way's loop word, one or more times over, from both ways held at the place, acts on the joint. -/
theorem the_second_ways_loop_word_n_plus_one_times_over_on_the_joint (p : V3) (n : ℕ) (J : APFPaper6.TwoWays.Joint2) :
    toC (APFOne.TubeJoint.runSecond tubeFormLinks (wordPowAt p (n + 1)) (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p p) =
      secondM ((((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) ^ (n + 1)) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *ᵥ toC J := by
  have h := APFOne.TubeJoint.both_ways_words_from_both_ways_at_a_place tubeFormLinks [] (wordPowAt p (n + 1)) p J
  rw [show APFOne.TubeJoint.runFirst tubeFormLinks [] (APFPaper6.TwoWaysGrid.onlyAtJ p p J) =
    APFPaper6.TwoWaysGrid.onlyAtJ p p J from rfl] at h
  have e : APFPaper6.TwoWaysGrid.swapJ (runThrough tubeFormLinks [] (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).1) p,
      runThrough tubeFormLinks [] (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).2) p) = J := by
    show APFPaper6.TwoWaysGrid.swapJ (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).1 p,
      onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).2 p) = J
    simp only [onlyAt, if_true, Prod.mk.eta, APFSib.Links.swapJ_swapJ]
  rw [h, e]
  refine APFOne.WithTheLink.toC_second_of (fun v => runThrough tubeFormLinks (wordPowAt p (n + 1)) (onlyAt p v) p) _
    (fun v => ?_) J
  rw [the_loop_word_n_plus_one_times_over]
  simp only [onlyAt, if_true]
  have h := cpart_of_n_turns 2 (turnSign p) (n + 1) v
  push_cast at h
  exact h

/-- Both ways' loop words, each one or more times over, from both ways held at the place, act on the joint. -/
theorem both_ways_loop_words_on_the_joint (p : V3) (n m : ℕ) (J : APFPaper6.TwoWays.Joint2) :
    toC (APFOne.TubeJoint.runSecond tubeFormLinks (wordPowAt p (m + 1))
        (APFOne.TubeJoint.runFirst tubeFormLinks (wordPowAt p (n + 1)) (APFPaper6.TwoWaysGrid.onlyAtJ p p J)) p p) =
      (secondM ((((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) ^ (m + 1)) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *
        firstM ((((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) ^ (n + 1)) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ))) *ᵥ
          toC J := by
  have hf : ∀ k : ℕ, ∀ v, cpart ((fun v => runThrough tubeFormLinks (wordPowAt p (k + 1)) (onlyAt p v) p) v) =
      ((((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) ^ (k + 1)) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *ᵥ cpart v := by
    intro k v
    show cpart (runThrough tubeFormLinks (wordPowAt p (k + 1)) (onlyAt p v) p) = _
    rw [the_loop_word_n_plus_one_times_over]
    simp only [onlyAt, if_true]
    have h := cpart_of_n_turns 2 (turnSign p) (k + 1) v
    push_cast at h
    exact h
  rw [APFOne.TubeJoint.both_ways_words_from_both_ways_at_a_place,
    APFOne.WithTheLink.toC_second_of _ _ (hf m), APFOne.WithTheLink.toC_first_of _ _ (hf n), Matrix.mulVec_mulVec]

theorem firstM_turn (c : ℂ) : firstM (c • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) = c • makingM true true := by
  rw [APFSib.Place.firstM_smul]; rfl

theorem secondM_turn (c : ℂ) : secondM (c • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) = c • makingM false true := by
  rw [APFSib.Place.secondM_smul]; rfl

theorem norm_making_entry_le_one (w s : Bool) (i j : Ix) : ‖makingM w s i j‖ ≤ 1 := by
  obtain ⟨i1, i2⟩ := i
  obtain ⟨j1, j2⟩ := j
  cases w <;> cases s <;> fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [makingM, firstM, secondM, sideM, ix, single, Matrix.one_apply]

theorem quarter_times (M : Matrix Ix Ix ℂ) : quarterM * M = I • M := by
  rw [quarterM, smul_mul_assoc, one_mul]

open Complex in
/-- Clause 16 for the joint at every place under the tube form: near the identity some count n, not nought, of the
place's turn is exp(t i), with t not nought and as small as wanted; each way's loop word twice n times over, from
both ways held at the place, acts on the joint by five to the n times exp(t i) times that way's making on the side
with the axis; and exp(t i) times a making is the making plus t times the quarter turn on it, up to t squared in
every entry. -/
theorem k3s_clause_16_for_the_joint_at_every_place_under_the_tube_form (p : V3) (eps : ℝ) (he : 0 < eps)
    (he1 : eps ≤ 1) :
    let u := if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z
    ∃ (n : ℕ) (t : ℝ), 0 < n ∧ 0 < |t| ∧ |t| < eps ∧ u ^ n = exp (t * I) ∧ ‖exp (t * I) - 1 - t * I‖ ≤ t ^ 2 ∧
      (∀ J : APFPaper6.TwoWays.Joint2, toC (APFOne.TubeJoint.runFirst tubeFormLinks (wordPowAt p (2 * n))
          (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p p) = ((5 : ℂ) ^ n * exp (t * I)) • (makingM true true *ᵥ toC J)) ∧
      (∀ J : APFPaper6.TwoWays.Joint2, toC (APFOne.TubeJoint.runSecond tubeFormLinks (wordPowAt p (2 * n))
          (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p p) = ((5 : ℂ) ^ n * exp (t * I)) • (makingM false true *ᵥ toC J)) ∧
      (∀ (w : Bool) (i j : Ix),
        ‖(exp (t * I) • makingM w true - makingM w true - (t : ℂ) • (quarterM * makingM w true)) i j‖ ≤ t ^ 2) := by
  intro u
  obtain ⟨n, t, ht0, hte, hu, hfirst, -⟩ := k3s_clause_16_at_every_place_under_the_tube_form p eps he he1
  have hn : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hu
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 hu.symm
    have ht : t = 2 * Real.pi * k := by
      have h := congrArg Complex.im hk
      simp at h
      linear_combination h
    have hk0 : k ≠ 0 := by
      rintro rfl; rw [ht] at ht0; simp at ht0
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    have hpi := Real.two_le_pi
    have habs : |t| = 2 * Real.pi * |(k : ℝ)| := by
      rw [ht, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
    nlinarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
  have hu' : (if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z) ^ (k + 1) =
      exp (t * I) := hu
  have hpow : ((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) ^ ((2 * k + 1) + 1) = (5 : ℂ) ^ (k + 1) * exp (t * I) := by
    rw [← h2, pow_mul, two_plus_sign_i_squared, mul_pow, hu']
  refine ⟨k + 1, t, Nat.succ_pos k, ht0, hte, hu, hfirst, fun J => ?_, fun J => ?_, fun w i j => ?_⟩
  · rw [h2, the_first_ways_loop_word_n_plus_one_times_over_on_the_joint, hpow, firstM_turn, smul_mulVec]
  · rw [h2, the_second_ways_loop_word_n_plus_one_times_over_on_the_joint, hpow, secondM_turn, smul_mulVec]
  · have e : exp (t * I) • makingM w true - makingM w true - (t : ℂ) • (quarterM * makingM w true) =
        (exp (t * I) - 1 - t * I) • makingM w true := by
      rw [quarter_times, smul_smul, sub_smul, sub_smul, one_smul]
    rw [e, Matrix.smul_apply, smul_eq_mul, norm_mul]
    calc ‖exp (t * I) - 1 - t * I‖ * ‖makingM w true i j‖ ≤ ‖exp (t * I) - 1 - t * I‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_making_entry_le_one w true i j) (norm_nonneg _)
      _ ≤ t ^ 2 := by rw [mul_one]; exact hfirst

open Complex in
/-- Some count of one or more of a place's turn comes nearer any turn than any fineness. -/
theorem some_count_of_one_or_more_comes_near_every_turn (p : V3) (phi eps : ℝ) (he : 0 < eps) :
    let u := if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z
    ∃ n : ℕ, ‖u ^ (n + 1) - exp (phi * I)‖ < eps := by
  intro u
  obtain ⟨hunit, hdense⟩ := the_turn_of_a_place_is_on_the_circle_and_its_whole_number_counts_come_near_every_turn p
  have hu1 : ‖u‖ = 1 := by have h := hunit 1; rw [pow_one] at h; exact h
  obtain ⟨m, hm⟩ := hdense (phi - Complex.arg u) eps he
  refine ⟨m, ?_⟩
  have hexp : exp ((Complex.arg u : ℂ) * I) = u := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [hu1, Complex.ofReal_one, one_mul] at h
    exact h
  have e2 : u * exp (((phi - Complex.arg u : ℝ) : ℂ) * I) = exp (phi * I) := by
    calc u * exp (((phi - Complex.arg u : ℝ) : ℂ) * I) =
        exp ((Complex.arg u : ℂ) * I) * exp (((phi - Complex.arg u : ℝ) : ℂ) * I) := by rw [hexp]
      _ = exp (phi * I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
  have e : u ^ (m + 1) - exp (phi * I) = u * (u ^ m - exp (((phi - Complex.arg u : ℝ) : ℂ) * I)) := by
    rw [mul_sub, e2, pow_succ']
  rw [e, norm_mul, hu1, one_mul]
  exact hm

open Complex in
/-- Clause 17 for the joint at every place under the tube form, in matrix form: for every rotation and every
fineness some count n, not nought, has every entry of u to the n times either way's making on the side with the
axis nearer the rotation times that making than the fineness; and each way's loop word twice n times over acts on
the joint by five to the n times u to the n times that making. -/
theorem k3s_clause_17_for_the_joint_at_every_place_under_the_tube_form (p : V3) (phi eps : ℝ) (he : 0 < eps) :
    let u := if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z
    ∃ n : ℕ, 0 < n ∧
      (∀ (w : Bool) (i j : Ix), ‖(u ^ n • makingM w true) i j - (exp (phi * I) • makingM w true) i j‖ < eps) ∧
      (∀ J : APFPaper6.TwoWays.Joint2, toC (APFOne.TubeJoint.runFirst tubeFormLinks (wordPowAt p (2 * n))
          (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p p) = ((5 : ℂ) ^ n * u ^ n) • (makingM true true *ᵥ toC J)) ∧
      (∀ J : APFPaper6.TwoWays.Joint2, toC (APFOne.TubeJoint.runSecond tubeFormLinks (wordPowAt p (2 * n))
          (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p p) = ((5 : ℂ) ^ n * u ^ n) • (makingM false true *ᵥ toC J)) := by
  intro u
  obtain ⟨k, hk⟩ := some_count_of_one_or_more_comes_near_every_turn p phi eps he
  have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
  have hpow : ((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) ^ ((2 * k + 1) + 1) = (5 : ℂ) ^ (k + 1) * u ^ (k + 1) := by
    rw [← h2, pow_mul, two_plus_sign_i_squared, mul_pow]
  refine ⟨k + 1, Nat.succ_pos k, fun w i j => ?_, fun J => ?_, fun J => ?_⟩
  · rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← sub_mul, norm_mul]
    calc ‖u ^ (k + 1) - exp (phi * I)‖ * ‖makingM w true i j‖ ≤ ‖u ^ (k + 1) - exp (phi * I)‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_making_entry_le_one w true i j) (norm_nonneg _)
      _ < eps := by rw [mul_one]; exact hk
  · rw [h2, the_first_ways_loop_word_n_plus_one_times_over_on_the_joint, hpow, firstM_turn, smul_mulVec]
  · rw [h2, the_second_ways_loop_word_n_plus_one_times_over_on_the_joint, hpow, secondM_turn, smul_mulVec]

/-- Distinct counts of a place's turn give distinct matrices on the joint, for either way's making. -/
theorem distinct_counts_give_distinct_matrices_on_the_joint (p : V3) (w : Bool) (n m : ℕ) :
    let u := if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z
    u ^ n • makingM w true = u ^ m • makingM w true → n = m := by
  intro u h
  have h1 := congrFun (congrFun h (0, 0)) (0, 0)
  simp only [Matrix.smul_apply, smul_eq_mul] at h1
  have e : makingM w true (0, 0) (0, 0) = 1 := by
    cases w <;> simp [makingM, firstM, secondM, sideM, ix, single, Matrix.one_apply]
  rw [e, mul_one, mul_one] at h1
  exact distinct_whole_number_counts_of_a_places_turn_are_distinct p n m h1

theorem firstM_secondM_commute (A B : Matrix (Fin 2) (Fin 2) ℂ) : Commute (firstM A) (secondM B) := by
  show firstM A * secondM B = secondM B * firstM A
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  rw [APFOne.WithTheLink.the_two_ways_matrices_together]
  simp only [Matrix.mul_apply, secondM, firstM, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem turns_of_one_way_commute (w c : ℂ) :
    Commute (w • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) (c • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) := by
  show _ * _ = _ * _
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm w c]

theorem firstM_commute (A B : Matrix (Fin 2) (Fin 2) ℂ) (h : Commute A B) : Commute (firstM A) (firstM B) := by
  show _ * _ = _ * _
  rw [← APFSib.Place.firstM_mul, ← APFSib.Place.firstM_mul, h.eq]

theorem secondM_commute (A B : Matrix (Fin 2) (Fin 2) ℂ) (h : Commute A B) : Commute (secondM A) (secondM B) := by
  show _ * _ = _ * _
  rw [← APFSib.Place.secondM_mul, ← APFSib.Place.secondM_mul, h.eq]

/-- Clause 19 for the joint at every place under the tube form: the quarter turn is in the real algebra of the
world's own words there (row 71), it commutes with every map of the joint, so no word or loop reverses it, and only
nought anticommutes with it. -/
theorem k3s_clause_19_for_the_joint_at_every_place_under_the_tube_form (p : V3) :
    quarterM ∈ Algebra.adjoin ℝ (APFOne.TubeWords.atAPlaceTubeWords p) ∧
    (∀ M : Matrix Ix Ix ℂ, M * quarterM = quarterM * M) ∧
    (∀ N : Matrix Ix Ix ℂ, N * quarterM = -(quarterM * N) → N = 0) :=
  ⟨APFOne.TubeWords.quarter_mem_words p, fun M => (APFSib.Clause21.quarterM_commutes M).eq.symm,
    APFSib.Clause21.nothing_but_nought_anticommutes_with_the_quarter_turn⟩

/-- Clause 20 for the joint at every place under the tube form: the joint's turns, the second way's turn after the
first's, each a complex number times its way's making on the side with the axis, commute with each other; each
way's turn commutes with the other way's; and each way's first-order generator, the quarter turn on its making,
commutes with every joint turn. -/
theorem k3s_clause_20_for_the_joint_at_every_place_under_the_tube_form :
    (∀ w c w' c' : ℂ, Commute (secondM (c • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *
        firstM (w • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)))
      (secondM (c' • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) * firstM (w' • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)))) ∧
    (∀ w c : ℂ, Commute (firstM (w • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)))
      (secondM (c • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)))) ∧
    (∀ (b : Bool) (w c : ℂ), Commute (quarterM * makingM b true)
      (secondM (c • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) * firstM (w • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)))) := by
  refine ⟨fun w c w' c' => ?_, fun w c => firstM_secondM_commute _ _, fun b w c => ?_⟩
  · exact ((secondM_commute _ _ (turns_of_one_way_commute c c')).mul_left
      (firstM_secondM_commute _ _)).mul_right
      (((firstM_secondM_commute _ _).symm).mul_left (firstM_commute _ _ (turns_of_one_way_commute w w')))
  · refine (APFSib.Clause21.quarterM_commutes _).mul_left ?_
    have hS : makingM b true = (1 : ℂ) • makingM b true := (one_smul ℂ _).symm
    cases b
    · rw [hS, ← secondM_turn]
      exact (secondM_commute _ _ (turns_of_one_way_commute 1 c)).mul_right (firstM_secondM_commute _ _).symm
    · rw [hS, ← firstM_turn]
      exact (firstM_secondM_commute _ _).mul_right (firstM_commute _ _ (turns_of_one_way_commute 1 w))

open Complex in
/-- Both ways' loop words, each twice one-or-more times over, from both ways held at the place, act on the joint by
the product of their turns times the corner where both keep the side with the axis. -/
theorem both_ways_loop_words_twice_over_on_the_joint (p : V3) (n m : ℕ) (J : APFPaper6.TwoWays.Joint2) :
    let u := if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z
    toC (APFOne.TubeJoint.runSecond tubeFormLinks (wordPowAt p (2 * (m + 1)))
        (APFOne.TubeJoint.runFirst tubeFormLinks (wordPowAt p (2 * (n + 1))) (APFPaper6.TwoWaysGrid.onlyAtJ p p J)) p p) =
      (((5 : ℂ) ^ (m + 1) * u ^ (m + 1)) * ((5 : ℂ) ^ (n + 1) * u ^ (n + 1))) •
        ((makingM false true * makingM true true) *ᵥ toC J) := by
  intro u
  have h2 : ∀ k : ℕ, 2 * (k + 1) = (2 * k + 1) + 1 := fun k => by ring
  have hpow : ∀ k : ℕ, ((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) ^ ((2 * k + 1) + 1) = (5 : ℂ) ^ (k + 1) * u ^ (k + 1) :=
    fun k => by rw [← h2, pow_mul, two_plus_sign_i_squared, mul_pow]
  rw [h2 n, h2 m, both_ways_loop_words_on_the_joint, hpow, hpow, secondM_turn, firstM_turn, smul_mul_smul_comm,
    smul_mulVec]

open Complex in
/-- Amendment D's S2: K3's clauses 16, 17, 19 and 20 for the joint at every place under the tube form. -/
theorem k3s_clauses_16_17_19_and_20_for_the_joint_at_every_place_under_the_tube_form (p : V3) :
    let u := if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z
    -- both ways' loop words on the joint
    (∀ (n m : ℕ) (J : APFPaper6.TwoWays.Joint2),
      toC (APFOne.TubeJoint.runSecond tubeFormLinks (wordPowAt p (2 * (m + 1)))
        (APFOne.TubeJoint.runFirst tubeFormLinks (wordPowAt p (2 * (n + 1))) (APFPaper6.TwoWaysGrid.onlyAtJ p p J)) p p) =
      (((5 : ℂ) ^ (m + 1) * u ^ (m + 1)) * ((5 : ℂ) ^ (n + 1) * u ^ (n + 1))) •
        ((makingM false true * makingM true true) *ᵥ toC J)) ∧
    -- clause 16
    (∀ eps : ℝ, 0 < eps → eps ≤ 1 →
      ∃ (n : ℕ) (t : ℝ), 0 < n ∧ 0 < |t| ∧ |t| < eps ∧ u ^ n = exp (t * I) ∧ ‖exp (t * I) - 1 - t * I‖ ≤ t ^ 2 ∧
        (∀ J : APFPaper6.TwoWays.Joint2, toC (APFOne.TubeJoint.runFirst tubeFormLinks (wordPowAt p (2 * n))
            (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p p) = ((5 : ℂ) ^ n * exp (t * I)) • (makingM true true *ᵥ toC J)) ∧
        (∀ J : APFPaper6.TwoWays.Joint2, toC (APFOne.TubeJoint.runSecond tubeFormLinks (wordPowAt p (2 * n))
            (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p p) = ((5 : ℂ) ^ n * exp (t * I)) • (makingM false true *ᵥ toC J)) ∧
        (∀ (w : Bool) (i j : Ix),
          ‖(exp (t * I) • makingM w true - makingM w true - (t : ℂ) • (quarterM * makingM w true)) i j‖ ≤ t ^ 2)) ∧
    (∀ (w : Bool) (n m : ℕ), u ^ n • makingM w true = u ^ m • makingM w true → n = m) ∧
    -- clause 17
    (∀ phi eps : ℝ, 0 < eps → ∃ n : ℕ, 0 < n ∧
      (∀ (w : Bool) (i j : Ix), ‖(u ^ n • makingM w true) i j - (exp (phi * I) • makingM w true) i j‖ < eps) ∧
      (∀ J : APFPaper6.TwoWays.Joint2, toC (APFOne.TubeJoint.runFirst tubeFormLinks (wordPowAt p (2 * n))
          (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p p) = ((5 : ℂ) ^ n * u ^ n) • (makingM true true *ᵥ toC J)) ∧
      (∀ J : APFPaper6.TwoWays.Joint2, toC (APFOne.TubeJoint.runSecond tubeFormLinks (wordPowAt p (2 * n))
          (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p p) = ((5 : ℂ) ^ n * u ^ n) • (makingM false true *ᵥ toC J))) ∧
    -- clause 19
    (quarterM ∈ Algebra.adjoin ℝ (APFOne.TubeWords.atAPlaceTubeWords p) ∧
      (∀ M : Matrix Ix Ix ℂ, M * quarterM = quarterM * M) ∧
      (∀ N : Matrix Ix Ix ℂ, N * quarterM = -(quarterM * N) → N = 0)) ∧
    -- clause 20
    ((∀ w c w' c' : ℂ, Commute (secondM (c • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *
        firstM (w • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)))
      (secondM (c' • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) * firstM (w' • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)))) ∧
    (∀ w c : ℂ, Commute (firstM (w • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)))
      (secondM (c • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)))) ∧
    (∀ (b : Bool) (w c : ℂ), Commute (quarterM * makingM b true)
      (secondM (c • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) * firstM (w • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ))))) :=
  ⟨fun n m J => both_ways_loop_words_twice_over_on_the_joint p n m J,
    fun eps he he1 => k3s_clause_16_for_the_joint_at_every_place_under_the_tube_form p eps he he1,
    fun w n m => distinct_counts_give_distinct_matrices_on_the_joint p w n m,
    fun phi eps he => k3s_clause_17_for_the_joint_at_every_place_under_the_tube_form p phi eps he,
    k3s_clause_19_for_the_joint_at_every_place_under_the_tube_form p,
    k3s_clause_20_for_the_joint_at_every_place_under_the_tube_form⟩

end APFSib.JointLoops
