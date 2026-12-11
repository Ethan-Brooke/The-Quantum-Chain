/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed)
name: APFSib_K3_clauses_16_17_19_and_20_for_the_joint_at_every_two_places_each_way_turns_alone_and_at_places_of_opposite_sign_the_two_loop_words_together_act_by_five_to_the_count
title: Amendment E's E-S3, item 2 (S2 at two places). K3's clauses 16, 17, 19 and 20 for the joint of the world of record under the tube form, with the first way held at one place and the second at another. Each way's loop word, at its own place, acts on the joint by its place's 2 + sign times i, to the count, times its making on the side with the axis. Both together act by the product. At two places of opposite sign the two turns cancel: the same count of each acts by five to the count on the corner, with no turn left. Each way alone still turns, so clauses 16 and 17 hold way by way, and clauses 19 and 20 hold as at one place
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Amendment E to THE ONE PLAN (of record 2026-11-27 22:05), E-S3: "S2 at two places,
 including the cancellation of the two turns at opposite signs." The author, 2026-11-28 07:02 Pacific: "Proceed".
 This seat's S2 file at a place, the builder's R4 file at two places (row 66: the_first_ways_word_from_
 both_ways_at_two_places, both_ways_words_from_both_ways_at_two_places), and the builder's row 71 file
 (quarter_mem_words2: the common quarter turn is in the real algebra of the world's words at two places).
status: Theorems about the SUPPLIED world of record under the tube form and the joint of two ways at two places.
 No declared input is used. Nothing is derived from the inputs.
statement: in words. Write E1 and E2 for the first and the second way's makings on the side with the axis, s(p)
 for a place's sign (minus one where its first two coordinates have the same parity, one where they differ) and
 u(p) for its turn (the three-four-five turn where s(p) is one, its conjugate where s(p) is minus one). The joint
 is held with the first way at p and the second at q alone, and read at (p, q).
 1. The first way's loop word at p, one or more times over, acts on the joint by the first way's matrix of
    (2 + s(p) i) to the count times the part with the axis; the second way's at q by the second way's matrix of
    (2 + s(q) i) to its count; both, the second after the first, by (2 + s(q) i)^m (2 + s(p) i)^n times E2 E1.
 2. Twice n times over, each way alone acts by five to the n times its place's turn to the n times its making.
 3. Two places one step apart along the first axis, or along the second, have opposite signs.
 4. At two places of opposite sign, (2 + s(q) i)^k (2 + s(p) i)^k is five to the k, and u(q) u(p) is one. So
    both loop words, the same count over, act on the joint by five to the count times E2 E1: the two turns cancel.
    With r more of the first, they act by five to the common count times (2 + s(p) i)^r times E2 E1: what is left
    is the first way's surplus.
 5. Clause 16 for the joint at two places, way by way: for every fineness up to one, some count n, not nought,
    has u(p) to the n equal to exp(t i) with t not nought and smaller in size than the fineness, and the first
    way's word twice n times over at p acts on the joint by five to the n times exp(t i) times E1; likewise the
    second way's at q, with u(q) and E2.
 6. Clause 17 for the joint at two places, way by way: for every rotation and every fineness some count n, not
    nought, has every entry of u(p) to the n times E1 nearer the rotation times E1 than the fineness, and the
    first way's word twice n times over at p acts by five to the n times u(p) to the n times E1; likewise the
    second way's at q.
 7. Clause 19 at two places: the quarter turn is in the real algebra of the world's own words at the two places,
    it commutes with every map of the joint, and only nought anticommutes with it.
 8. Clause 20, as at one place: the joint's turns commute with each other, each way's turn with the other's, and
    each way's first-order generator commutes with every joint turn.
 9. The theorem of the file joins 1 and 3 to 8.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K3, or any of its clauses, is discharged. Nothing here is a gauge group or a field.
 Item 4 is what two places add. The joint's turn is not one turn but a pair, one for each way at its own place.
 Where the two places' signs agree, the pair compounds, as at one place. Where they differ, the same count of both
 is a positive scale on the corner, and only a difference of counts turns it. Clauses 16 and 17 are met way by
 way, as at one place. Nothing here says that clause 16 or 17 asks for both ways' words at once, or that it does not.
-/
import Theorems.Thm_APFSib_K3_clauses_16_17_19_and_20_for_the_joint_under_the_tube_form_at_every_place_each_ways_loop_word_acts_on_the_joint_by_five_to_the_n_times_its_turn_on_its_making_with_the_axis
import Theorems.Thm_APFOne_R4_under_the_tube_form_at_every_two_places_the_joints_sixteen_record_weights_are_the_single_links_clause_7a_holds_and_K4_and_K5_hold
import Theorems.Thm_APFOne_under_the_tube_form_the_common_quarter_turn_comes_from_six_ticks_read_back_to_either_side_so_clauses_4_and_21_hold_from_the_worlds_own_words

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFOne.TubeForm Matrix Complex APFSib.Place
  APFSib.TubeLoops APFSib.JointLoops

namespace APFSib.JointLoopsTwo

/-- A place's loop word, one or more times over, read on one way's number, as a matrix on its two parts. -/
theorem the_loop_word_on_a_number (p : V3) (k : ℕ) (v : Num4) :
    cpart ((fun v => runThrough tubeFormLinks (wordPowAt p (k + 1)) (onlyAt p v) p) v) =
      ((((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) ^ (k + 1)) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *ᵥ cpart v := by
  show cpart (runThrough tubeFormLinks (wordPowAt p (k + 1)) (onlyAt p v) p) = _
  rw [the_loop_word_n_plus_one_times_over]
  simp only [onlyAt, if_true]
  have h := cpart_of_n_turns 2 (turnSign p) (k + 1) v
  push_cast at h
  exact h

/-- 1. The first way's loop word at its place, from the joint held at two places. -/
theorem the_first_ways_loop_word_at_its_place_on_the_joint_at_two_places (p q : V3) (n : ℕ)
    (J : APFPaper6.TwoWays.Joint2) :
    toC (APFOne.TubeJoint.runFirst tubeFormLinks (wordPowAt p (n + 1)) (APFPaper6.TwoWaysGrid.onlyAtJ p q J) p q) =
      firstM ((((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) ^ (n + 1)) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *ᵥ
        toC J := by
  rw [APFOne.TwoPlaces.the_first_ways_word_from_both_ways_at_two_places, if_pos rfl]
  exact APFOne.WithTheLink.toC_first_of (fun v => runThrough tubeFormLinks (wordPowAt p (n + 1)) (onlyAt p v) p) _
    (the_loop_word_on_a_number p n) J

/-- 1. The second way's loop word at its place, from the joint held at two places. -/
theorem the_second_ways_loop_word_at_its_place_on_the_joint_at_two_places (p q : V3) (m : ℕ)
    (J : APFPaper6.TwoWays.Joint2) :
    toC (APFOne.TubeJoint.runSecond tubeFormLinks (wordPowAt q (m + 1)) (APFPaper6.TwoWaysGrid.onlyAtJ p q J) p q) =
      secondM ((((2 : ℂ) + ((turnSign q : ℤ) : ℂ) * I) ^ (m + 1)) • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *ᵥ
        toC J := by
  have h := APFOne.TwoPlaces.both_ways_words_from_both_ways_at_two_places tubeFormLinks [] (wordPowAt q (m + 1)) p q J
  rw [show APFOne.TubeJoint.runFirst tubeFormLinks [] (APFPaper6.TwoWaysGrid.onlyAtJ p q J) =
    APFPaper6.TwoWaysGrid.onlyAtJ p q J from rfl] at h
  have e : APFPaper6.TwoWaysGrid.swapJ (runThrough tubeFormLinks [] (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).1) p,
      runThrough tubeFormLinks [] (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).2) p) = J := by
    show APFPaper6.TwoWaysGrid.swapJ (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).1 p,
      onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).2 p) = J
    simp only [onlyAt, if_true, Prod.mk.eta, APFSib.Links.swapJ_swapJ]
  rw [h, e]
  exact APFOne.WithTheLink.toC_second_of (fun v => runThrough tubeFormLinks (wordPowAt q (m + 1)) (onlyAt q v) q) _
    (the_loop_word_on_a_number q m) J

/-- 1. Both ways' loop words, each at its own place, from the joint held at two places. -/
theorem both_ways_loop_words_at_their_places_on_the_joint_at_two_places (p q : V3) (n m : ℕ)
    (J : APFPaper6.TwoWays.Joint2) :
    toC (APFOne.TubeJoint.runSecond tubeFormLinks (wordPowAt q (m + 1))
        (APFOne.TubeJoint.runFirst tubeFormLinks (wordPowAt p (n + 1)) (APFPaper6.TwoWaysGrid.onlyAtJ p q J)) p q) =
      ((((2 : ℂ) + ((turnSign q : ℤ) : ℂ) * I) ^ (m + 1)) * (((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) ^ (n + 1))) •
        ((makingM false true * makingM true true) *ᵥ toC J) := by
  rw [APFOne.TwoPlaces.both_ways_words_from_both_ways_at_two_places,
    APFOne.WithTheLink.toC_second_of _ _ (the_loop_word_on_a_number q m),
    APFOne.WithTheLink.toC_first_of _ _ (the_loop_word_on_a_number p n), Matrix.mulVec_mulVec, secondM_turn,
    firstM_turn, smul_mul_smul_comm, smul_mulVec]

/-- 2. The first way's loop word at its place, twice one-or-more times over, from the joint held at two places. -/
theorem the_first_ways_loop_word_twice_over_at_two_places (p q : V3) (k : ℕ) (J : APFPaper6.TwoWays.Joint2) :
    toC (APFOne.TubeJoint.runFirst tubeFormLinks (wordPowAt p (2 * (k + 1))) (APFPaper6.TwoWaysGrid.onlyAtJ p q J)
      p q) = ((5 : ℂ) ^ (k + 1) *
        (if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z) ^ (k + 1)) •
          (makingM true true *ᵥ toC J) := by
  have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
  rw [h2, the_first_ways_loop_word_at_its_place_on_the_joint_at_two_places, ← h2, pow_mul, two_plus_sign_i_squared,
    mul_pow, firstM_turn, smul_mulVec]

/-- 2. The second way's loop word at its place, twice one-or-more times over, from the joint held at two places. -/
theorem the_second_ways_loop_word_twice_over_at_two_places (p q : V3) (k : ℕ) (J : APFPaper6.TwoWays.Joint2) :
    toC (APFOne.TubeJoint.runSecond tubeFormLinks (wordPowAt q (2 * (k + 1))) (APFPaper6.TwoWaysGrid.onlyAtJ p q J)
      p q) = ((5 : ℂ) ^ (k + 1) *
        (if turnSign q = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z) ^ (k + 1)) •
          (makingM false true *ᵥ toC J) := by
  have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
  rw [h2, the_second_ways_loop_word_at_its_place_on_the_joint_at_two_places, ← h2, pow_mul, two_plus_sign_i_squared,
    mul_pow, secondM_turn, smul_mulVec]

/-- 3. Two places one step apart along the first axis have opposite signs. -/
theorem a_step_along_the_first_axis_turns_the_sign_over (p : V3) :
    turnSign ⟨p.x + 1, p.y, p.z⟩ = -turnSign p := by
  unfold turnSign
  dsimp only
  split_ifs <;> omega

/-- 3. Two places one step apart along the second axis have opposite signs. -/
theorem a_step_along_the_second_axis_turns_the_sign_over (p : V3) :
    turnSign ⟨p.x, p.y + 1, p.z⟩ = -turnSign p := by
  unfold turnSign
  dsimp only
  split_ifs <;> omega

/-- 4. At places of opposite sign, the two places' 2 + sign times i, each to the same count, multiply to five to
the count. -/
theorem at_opposite_signs_the_two_counts_multiply_to_five_to_the_count (p q : V3) (h : turnSign q = -turnSign p)
    (k : ℕ) :
    ((2 : ℂ) + ((turnSign q : ℤ) : ℂ) * I) ^ k * ((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) ^ k = 5 ^ k := by
  rw [← mul_pow]
  congr 1
  rw [h]
  rcases turnSign_cases p with hp | hp
  · rw [hp]
    push_cast
    ring_nf
    rw [I_sq]
    norm_num
  · rw [hp]
    push_cast
    ring_nf
    rw [I_sq]
    norm_num

/-- 4. At places of opposite sign, the two places' turns multiply to one. -/
theorem at_opposite_signs_the_two_turns_multiply_to_one (p q : V3) (h : turnSign q = -turnSign p) :
    (if turnSign q = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z) *
      (if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z) = 1 := by
  have e := at_opposite_signs_the_two_counts_multiply_to_five_to_the_count p q h 2
  rw [two_plus_sign_i_squared, two_plus_sign_i_squared] at e
  have e' : (25 : ℂ) * ((if turnSign q = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z) *
      (if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z)) = 25 * 1 := by
    linear_combination e
  exact mul_left_cancel₀ (by norm_num) e'

/-- 4. At places of opposite sign, both loop words the same count over act on the joint by five to the count on
the corner where both ways keep the side with the axis: the two turns cancel. -/
theorem at_opposite_signs_both_loop_words_the_same_count_over_act_by_five_to_the_count (p q : V3)
    (h : turnSign q = -turnSign p) (n : ℕ) (J : APFPaper6.TwoWays.Joint2) :
    toC (APFOne.TubeJoint.runSecond tubeFormLinks (wordPowAt q (n + 1))
        (APFOne.TubeJoint.runFirst tubeFormLinks (wordPowAt p (n + 1)) (APFPaper6.TwoWaysGrid.onlyAtJ p q J)) p q) =
      ((5 : ℂ) ^ (n + 1)) • ((makingM false true * makingM true true) *ᵥ toC J) := by
  rw [both_ways_loop_words_at_their_places_on_the_joint_at_two_places,
    at_opposite_signs_the_two_counts_multiply_to_five_to_the_count p q h]

/-- 4. At places of opposite sign, with r more of the first way's loop word, both act by five to the common count
times the first way's surplus. -/
theorem at_opposite_signs_what_is_left_is_the_first_ways_surplus (p q : V3) (h : turnSign q = -turnSign p)
    (n r : ℕ) (J : APFPaper6.TwoWays.Joint2) :
    toC (APFOne.TubeJoint.runSecond tubeFormLinks (wordPowAt q (n + 1))
        (APFOne.TubeJoint.runFirst tubeFormLinks (wordPowAt p (n + r + 1)) (APFPaper6.TwoWaysGrid.onlyAtJ p q J)) p q) =
      ((5 : ℂ) ^ (n + 1) * ((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) ^ r) •
        ((makingM false true * makingM true true) *ᵥ toC J) := by
  have e : ((2 : ℂ) + ((turnSign q : ℤ) : ℂ) * I) ^ (n + 1) * ((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) ^ (n + r + 1) =
      (5 : ℂ) ^ (n + 1) * ((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) ^ r := by
    rw [show n + r + 1 = (n + 1) + r by ring, pow_add ((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) (n + 1) r, ← mul_assoc,
      at_opposite_signs_the_two_counts_multiply_to_five_to_the_count p q h]
  rw [both_ways_loop_words_at_their_places_on_the_joint_at_two_places, e]

open Complex in
/-- 5. Clause 16 for the joint at every two places under the tube form, way by way. -/
theorem k3s_clause_16_for_the_joint_at_every_two_places_under_the_tube_form (p q : V3) (eps : ℝ) (he : 0 < eps)
    (he1 : eps ≤ 1) :
    (∃ (n : ℕ) (t : ℝ), 0 < n ∧ 0 < |t| ∧ |t| < eps ∧
      (if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z) ^ n =
        exp (t * I) ∧ ‖exp (t * I) - 1 - t * I‖ ≤ t ^ 2 ∧
      ∀ J : APFPaper6.TwoWays.Joint2, toC (APFOne.TubeJoint.runFirst tubeFormLinks (wordPowAt p (2 * n))
          (APFPaper6.TwoWaysGrid.onlyAtJ p q J) p q) = ((5 : ℂ) ^ n * exp (t * I)) • (makingM true true *ᵥ toC J)) ∧
    (∃ (n : ℕ) (t : ℝ), 0 < n ∧ 0 < |t| ∧ |t| < eps ∧
      (if turnSign q = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z) ^ n =
        exp (t * I) ∧ ‖exp (t * I) - 1 - t * I‖ ≤ t ^ 2 ∧
      ∀ J : APFPaper6.TwoWays.Joint2, toC (APFOne.TubeJoint.runSecond tubeFormLinks (wordPowAt q (2 * n))
          (APFPaper6.TwoWaysGrid.onlyAtJ p q J) p q) = ((5 : ℂ) ^ n * exp (t * I)) • (makingM false true *ᵥ toC J)) := by
  constructor
  · obtain ⟨n, t, hn, ht0, hte, hu, hfirst, -, -, -⟩ :=
      k3s_clause_16_for_the_joint_at_every_place_under_the_tube_form p eps he he1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hn)
    refine ⟨k + 1, t, hn, ht0, hte, hu, hfirst, fun J => ?_⟩
    rw [the_first_ways_loop_word_twice_over_at_two_places]
    exact congrArg (fun c : ℂ => ((5 : ℂ) ^ (k + 1) * c) • (makingM true true *ᵥ toC J)) hu
  · obtain ⟨n, t, hn, ht0, hte, hu, hfirst, -, -, -⟩ :=
      k3s_clause_16_for_the_joint_at_every_place_under_the_tube_form q eps he he1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hn)
    refine ⟨k + 1, t, hn, ht0, hte, hu, hfirst, fun J => ?_⟩
    rw [the_second_ways_loop_word_twice_over_at_two_places]
    exact congrArg (fun c : ℂ => ((5 : ℂ) ^ (k + 1) * c) • (makingM false true *ᵥ toC J)) hu

open Complex in
/-- 6. Clause 17 for the joint at every two places under the tube form, way by way, in matrix form. -/
theorem k3s_clause_17_for_the_joint_at_every_two_places_under_the_tube_form (p q : V3) (phi eps : ℝ)
    (he : 0 < eps) :
    (∃ n : ℕ, 0 < n ∧
      (∀ (i j : Ix), ‖(((if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z) ^
          n) • makingM true true) i j - (exp (phi * I) • makingM true true) i j‖ < eps) ∧
      ∀ J : APFPaper6.TwoWays.Joint2, toC (APFOne.TubeJoint.runFirst tubeFormLinks (wordPowAt p (2 * n))
          (APFPaper6.TwoWaysGrid.onlyAtJ p q J) p q) = ((5 : ℂ) ^ n *
            (if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z) ^ n) •
              (makingM true true *ᵥ toC J)) ∧
    (∃ n : ℕ, 0 < n ∧
      (∀ (i j : Ix), ‖(((if turnSign q = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z) ^
          n) • makingM false true) i j - (exp (phi * I) • makingM false true) i j‖ < eps) ∧
      ∀ J : APFPaper6.TwoWays.Joint2, toC (APFOne.TubeJoint.runSecond tubeFormLinks (wordPowAt q (2 * n))
          (APFPaper6.TwoWaysGrid.onlyAtJ p q J) p q) = ((5 : ℂ) ^ n *
            (if turnSign q = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z) ^ n) •
              (makingM false true *ᵥ toC J)) := by
  constructor
  · obtain ⟨n, hn, hnear, -, -⟩ := k3s_clause_17_for_the_joint_at_every_place_under_the_tube_form p phi eps he
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hn)
    exact ⟨k + 1, hn, hnear true, fun J => the_first_ways_loop_word_twice_over_at_two_places p q k J⟩
  · obtain ⟨n, hn, hnear, -, -⟩ := k3s_clause_17_for_the_joint_at_every_place_under_the_tube_form q phi eps he
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hn)
    exact ⟨k + 1, hn, hnear false, fun J => the_second_ways_loop_word_twice_over_at_two_places p q k J⟩

/-- 7. Clause 19 for the joint at every two places under the tube form. -/
theorem k3s_clause_19_for_the_joint_at_every_two_places_under_the_tube_form (p q : V3) :
    quarterM ∈ Algebra.adjoin ℝ (APFOne.TubeWords.atTwoPlacesWords p q) ∧
    (∀ M : Matrix Ix Ix ℂ, M * quarterM = quarterM * M) ∧
    (∀ N : Matrix Ix Ix ℂ, N * quarterM = -(quarterM * N) → N = 0) :=
  ⟨APFOne.TubeWords.quarter_mem_words2 p q, fun M => (APFSib.Clause21.quarterM_commutes M).eq.symm,
    APFSib.Clause21.nothing_but_nought_anticommutes_with_the_quarter_turn⟩

open Complex in
/-- E-S3, item 2: K3's clauses 16, 17, 19 and 20 for the joint at every two places under the tube form, with the
cancellation of the two turns at places of opposite sign. -/
theorem k3s_clauses_16_17_19_and_20_for_the_joint_at_every_two_places_under_the_tube_form (p q : V3) :
    -- 1. both ways' loop words, each at its own place
    (∀ (n m : ℕ) (J : APFPaper6.TwoWays.Joint2),
      toC (APFOne.TubeJoint.runSecond tubeFormLinks (wordPowAt q (m + 1))
        (APFOne.TubeJoint.runFirst tubeFormLinks (wordPowAt p (n + 1)) (APFPaper6.TwoWaysGrid.onlyAtJ p q J)) p q) =
      ((((2 : ℂ) + ((turnSign q : ℤ) : ℂ) * I) ^ (m + 1)) * (((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) ^ (n + 1))) •
        ((makingM false true * makingM true true) *ᵥ toC J)) ∧
    -- 3. a step along the first or second axis turns the sign over
    (turnSign ⟨p.x + 1, p.y, p.z⟩ = -turnSign p ∧ turnSign ⟨p.x, p.y + 1, p.z⟩ = -turnSign p) ∧
    -- 4. at places of opposite sign the two turns cancel
    (turnSign q = -turnSign p →
      (if turnSign q = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z) *
        (if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z) = 1 ∧
      (∀ (n : ℕ) (J : APFPaper6.TwoWays.Joint2),
        toC (APFOne.TubeJoint.runSecond tubeFormLinks (wordPowAt q (n + 1))
          (APFOne.TubeJoint.runFirst tubeFormLinks (wordPowAt p (n + 1)) (APFPaper6.TwoWaysGrid.onlyAtJ p q J)) p q) =
        ((5 : ℂ) ^ (n + 1)) • ((makingM false true * makingM true true) *ᵥ toC J)) ∧
      (∀ (n r : ℕ) (J : APFPaper6.TwoWays.Joint2),
        toC (APFOne.TubeJoint.runSecond tubeFormLinks (wordPowAt q (n + 1))
          (APFOne.TubeJoint.runFirst tubeFormLinks (wordPowAt p (n + r + 1))
            (APFPaper6.TwoWaysGrid.onlyAtJ p q J)) p q) =
        ((5 : ℂ) ^ (n + 1) * ((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) ^ r) •
          ((makingM false true * makingM true true) *ᵥ toC J))) ∧
    -- 5. clause 16, way by way
    (∀ eps : ℝ, 0 < eps → eps ≤ 1 →
      (∃ (n : ℕ) (t : ℝ), 0 < n ∧ 0 < |t| ∧ |t| < eps ∧
        (if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z) ^ n =
          exp (t * I) ∧ ‖exp (t * I) - 1 - t * I‖ ≤ t ^ 2 ∧
        ∀ J : APFPaper6.TwoWays.Joint2, toC (APFOne.TubeJoint.runFirst tubeFormLinks (wordPowAt p (2 * n))
            (APFPaper6.TwoWaysGrid.onlyAtJ p q J) p q) = ((5 : ℂ) ^ n * exp (t * I)) • (makingM true true *ᵥ toC J)) ∧
      (∃ (n : ℕ) (t : ℝ), 0 < n ∧ 0 < |t| ∧ |t| < eps ∧
        (if turnSign q = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z) ^ n =
          exp (t * I) ∧ ‖exp (t * I) - 1 - t * I‖ ≤ t ^ 2 ∧
        ∀ J : APFPaper6.TwoWays.Joint2, toC (APFOne.TubeJoint.runSecond tubeFormLinks (wordPowAt q (2 * n))
            (APFPaper6.TwoWaysGrid.onlyAtJ p q J) p q) = ((5 : ℂ) ^ n * exp (t * I)) •
              (makingM false true *ᵥ toC J))) ∧
    -- 6. clause 17, way by way
    (∀ phi eps : ℝ, 0 < eps →
      (∃ n : ℕ, 0 < n ∧
        (∀ (i j : Ix), ‖(((if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z) ^
            n) • makingM true true) i j - (exp (phi * I) • makingM true true) i j‖ < eps) ∧
        ∀ J : APFPaper6.TwoWays.Joint2, toC (APFOne.TubeJoint.runFirst tubeFormLinks (wordPowAt p (2 * n))
            (APFPaper6.TwoWaysGrid.onlyAtJ p q J) p q) = ((5 : ℂ) ^ n *
              (if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z) ^ n) •
                (makingM true true *ᵥ toC J)) ∧
      (∃ n : ℕ, 0 < n ∧
        (∀ (i j : Ix), ‖(((if turnSign q = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z) ^
            n) • makingM false true) i j - (exp (phi * I) • makingM false true) i j‖ < eps) ∧
        ∀ J : APFPaper6.TwoWays.Joint2, toC (APFOne.TubeJoint.runSecond tubeFormLinks (wordPowAt q (2 * n))
            (APFPaper6.TwoWaysGrid.onlyAtJ p q J) p q) = ((5 : ℂ) ^ n *
              (if turnSign q = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z) ^ n) •
                (makingM false true *ᵥ toC J))) ∧
    -- 7. clause 19 at the two places
    (quarterM ∈ Algebra.adjoin ℝ (APFOne.TubeWords.atTwoPlacesWords p q) ∧
      (∀ M : Matrix Ix Ix ℂ, M * quarterM = quarterM * M) ∧
      (∀ N : Matrix Ix Ix ℂ, N * quarterM = -(quarterM * N) → N = 0)) ∧
    -- 8. clause 20, as at one place
    ((∀ w c w' c' : ℂ, Commute (secondM (c • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *
        firstM (w • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)))
      (secondM (c' • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) * firstM (w' • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)))) ∧
    (∀ w c : ℂ, Commute (firstM (w • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)))
      (secondM (c • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)))) ∧
    (∀ (b : Bool) (w c : ℂ), Commute (quarterM * makingM b true)
      (secondM (c • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) * firstM (w • single (0 : Fin 2) (0 : Fin 2) (1 : ℂ))))) :=
  ⟨fun n m J => both_ways_loop_words_at_their_places_on_the_joint_at_two_places p q n m J,
    ⟨a_step_along_the_first_axis_turns_the_sign_over p, a_step_along_the_second_axis_turns_the_sign_over p⟩,
    fun h => ⟨at_opposite_signs_the_two_turns_multiply_to_one p q h,
      fun n J => at_opposite_signs_both_loop_words_the_same_count_over_act_by_five_to_the_count p q h n J,
      fun n r J => at_opposite_signs_what_is_left_is_the_first_ways_surplus p q h n r J⟩,
    fun eps he he1 => k3s_clause_16_for_the_joint_at_every_two_places_under_the_tube_form p q eps he he1,
    fun phi eps he => k3s_clause_17_for_the_joint_at_every_two_places_under_the_tube_form p q phi eps he,
    k3s_clause_19_for_the_joint_at_every_two_places_under_the_tube_form p q,
    k3s_clause_20_for_the_joint_at_every_place_under_the_tube_form⟩

end APFSib.JointLoopsTwo
