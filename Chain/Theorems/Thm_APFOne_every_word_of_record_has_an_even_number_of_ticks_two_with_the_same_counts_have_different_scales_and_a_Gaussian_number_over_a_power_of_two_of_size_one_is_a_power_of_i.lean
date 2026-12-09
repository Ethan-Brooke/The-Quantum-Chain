/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFOne_every_word_of_record_has_an_even_number_of_ticks_two_with_the_same_counts_have_different_scales_and_a_Gaussian_number_over_a_power_of_two_of_size_one_is_a_power_of_i
title: The three facts of E-B2's tee-up: every word of record has an even number of ticks; the plane undoing words at the classes (0, 0) and (1, 0) have the same counts of ticks and of makings of each side and different scales, so no normalization fixed by those counts makes both isometries; and a Gaussian number over a power of two of modulus one is a power of i, so the tie's (3 + 4i)/5 is no such number
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 06:09 Pacific: "E-B2: (a). The integer world stays, read up to a
 positive scale as call 37 ruled. The three facts of the tee-up are typed, and normalization is looked at again
 after E-B3. Call C stays open." This seat's tee-up of 05:57 (TEE_UP_E_B2_normalization_…), its section 2, and its
 script. The words as filed: Sib's loop and undoing words and her class words; the tie's words at every place
 (rows 68 and 76); the plane words at every place (row 87), used as they stand.
status: Theorems about the SUPPLIED world of record under the tube form, and two of plain arithmetic. Nothing is
 derived from the inputs.
statement: in words.
 1. The ticks of each one-way list of record, counted: twelve for one way's loop and undoing words and for each
    class's loop word; eighteen, twenty-four or thirty-six for the tie's lists at every place; six for the six ticks.
 2. So every word of record has an even number of ticks: the tie's loop 24, its undoing word 60, the plane repeat 54
    and the plane undoing word 72, at every place.
 3. At every place the plane undoing word is two exchanged segments, the second way's lists the class's closed list
    and the class's second list.
 4. At the class places (0, 0, 0) and (1, 0, 0) those two lists have the same ticks, thirty-six and twenty-four,
    and the same makings, two with the axis and two against.
 5. Yet the undoing word's map of the opposite corners has diagonal entries of size squared 102400² at the first
    and 12800² at the second, while the repeat's have 2560² at both.
 6. So for any rule that gives a real number to each count of ticks, makings with and makings against, the rule's
    number times the undoing word's map is an isometry of the opposite corners at no more than one of the two
    places.
 7. If a² + b² = 4ᵏ for whole numbers a and b, then one of them is nought and the other is 2ᵏ or minus 2ᵏ.
 8. So a number (a + bi)/2ᵏ of size one is 1, i, -1 or -i, and its fourth power is one.
 9. (3 + 4i)/5 has size one and is not 1, i, -1 or -i, so it is no such number.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. E-B2 is ruled (a): nothing here
 re-types a row or changes the world's numbers. The remark of the tee-up on numbers over a power of two with the
 eighth root of one adjoined stays by hand. Nothing here says a weight, a state, a share or a ratio is a
 probability.
-/
import Definitions.Def_APFOne_TheTieOnTheWholeTwoCornerPlaneAtEveryPlaceTheRepeatAndItsUndoingWordByClassTheExchangedSegmentAtAPlaceTheirMatricesAndFactors
import Definitions.Def_APFOne_TheTiesLoopAtEveryPlaceUnderTheTubeFormTheWordAtEachPlaceItsMatrixTheRepeatTheSignAndSixHeld
import Definitions.Def_APFSib_ALoopWordForEachClassOfPlaceUnderTheTubeForm
import Definitions.Def_APFSib_TheRealMatrixOfAComplexNumberOnThePlaneOfAPartAndASecondLoopWordOfOneWayThatUndoesTheFirst
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

open APFPaper6.TurnRule3 APFOne.Mirror APFSib.Holonomy Matrix Complex

namespace APFOne.ScaleFacts

/-! ## 1. The ticks of each one-way list of record -/

theorem the_loop_word_has_twelve_ticks : (axesOf loopWord).length = 12 := by decide

theorem the_undoing_loop_word_has_twelve_ticks : (axesOf undoWord).length = 12 := by decide

theorem six_ticks_have_six_ticks : (axesOf sixTickList).length = 6 := by decide

theorem each_class_loop_word_has_twelve_ticks (c : V3) :
    (axesOf (APFSib.TubeLoops.classWord c)).length = 12 := by
  unfold APFSib.TubeLoops.classWord
  split_ifs <;> decide

theorem the_ties_loop_list_has_eighteen_ticks_at_every_place (p : V3) :
    (axesOf (APFOne.TieEvery.tieWordAt p)).length = 18 := by
  unfold APFOne.TieEvery.tieWordAt
  split_ifs <;> simp [axesOf, nineTicks, threeTicks, sixTickList]

theorem the_ties_first_undoing_list_has_twenty_four_ticks_at_every_place (p : V3) :
    (axesOf (APFOne.TieUndoEvery.undoAAt p)).length = 24 := by
  unfold APFOne.TieUndoEvery.undoAAt
  split_ifs <;> simp [axesOf, nineTicks, threeTicks, sixTickList]

theorem the_ties_second_undoing_list_has_twenty_four_ticks_at_every_place (p : V3) :
    (axesOf (APFOne.TieUndoEvery.undoBAt p)).length = 24 := by
  unfold APFOne.TieUndoEvery.undoBAt
  split_ifs <;> simp [axesOf, nineTicks, threeTicks, sixTickList]

theorem the_plane_repeats_first_list_has_eighteen_ticks_at_every_place (p : V3) :
    (axesOf (APFOne.TiePlaneEvery.repAAt p)).length = 18 := by
  unfold APFOne.TiePlaneEvery.repAAt
  split_ifs <;> simp [axesOf, nineTicks]

theorem the_plane_repeats_second_list_has_twenty_four_ticks_at_every_place (p : V3) :
    (axesOf (APFOne.TiePlaneEvery.repBAt p)).length = 24 := by
  unfold APFOne.TiePlaneEvery.repBAt
  split_ifs <;> simp [axesOf, nineTicks, threeTicks]

theorem the_plane_undoings_closed_list_has_thirty_six_ticks_at_every_place (p : V3) :
    (axesOf (APFOne.TiePlaneEvery.undoSAAt p)).length = 36 := by
  unfold APFOne.TiePlaneEvery.undoSAAt
  split_ifs <;> simp [axesOf, nineTicks, threeTicks]

/-! ## 2. Every word of record has an even number of ticks -/

theorem every_word_of_record_has_an_even_number_of_ticks (p : V3) :
    Even (axesOf (APFSib.TubeLoops.classWord p)).length ∧
    (axesOf (APFOne.TieEvery.tieWordAt p)).length + (axesOf sixTickList).length = 24 ∧
    (axesOf (APFOne.TieUndoEvery.undoAAt p)).length + (axesOf (APFOne.TieUndoEvery.undoBAt p)).length +
      2 * (axesOf sixTickList).length = 60 ∧
    (axesOf (APFOne.TiePlaneEvery.repAAt p)).length + (axesOf (APFOne.TiePlaneEvery.repBAt p)).length +
      2 * (axesOf sixTickList).length = 54 ∧
    (axesOf (APFOne.TiePlaneEvery.undoSAAt p)).length + (axesOf (APFOne.TiePlaneEvery.repBAt p)).length +
      2 * (axesOf sixTickList).length = 72 ∧
    Even (24 : ℕ) ∧ Even (60 : ℕ) ∧ Even (54 : ℕ) ∧ Even (72 : ℕ) := by
  rw [each_class_loop_word_has_twelve_ticks, the_ties_loop_list_has_eighteen_ticks_at_every_place,
    six_ticks_have_six_ticks, the_ties_first_undoing_list_has_twenty_four_ticks_at_every_place,
    the_ties_second_undoing_list_has_twenty_four_ticks_at_every_place,
    the_plane_repeats_first_list_has_eighteen_ticks_at_every_place,
    the_plane_repeats_second_list_has_twenty_four_ticks_at_every_place,
    the_plane_undoings_closed_list_has_thirty_six_ticks_at_every_place]
  decide

/-! ## 3 and 4. The plane undoing word, and its counts at two class places -/

theorem the_plane_undoing_word_is_two_exchanged_segments_at_every_place (p : V3)
    (J : APFPaper6.TwoWays.Joint2) :
    APFOne.TiePlaneEvery.planeUndoAt p J =
      APFOne.TiePlaneEvery.swapSegmentAt p (APFOne.TiePlaneEvery.repBAt p)
        (APFOne.TiePlaneEvery.swapSegmentAt p (APFOne.TiePlaneEvery.undoSAAt p) J) := rfl

theorem at_two_class_places_the_undoing_lists_have_the_same_ticks_and_makings :
    (axesOf (APFOne.TiePlaneEvery.undoSAAt ⟨0, 0, 0⟩)).length =
      (axesOf (APFOne.TiePlaneEvery.undoSAAt ⟨1, 0, 0⟩)).length ∧
    (axesOf (APFOne.TiePlaneEvery.repBAt ⟨0, 0, 0⟩)).length =
      (axesOf (APFOne.TiePlaneEvery.repBAt ⟨1, 0, 0⟩)).length ∧
    ((APFOne.TiePlaneEvery.undoSAAt ⟨0, 0, 0⟩ ++ APFOne.TiePlaneEvery.repBAt ⟨0, 0, 0⟩).filterMap
        (fun s => match s with | OneStep.make _ b => some b | _ => none)).count true = 2 ∧
    ((APFOne.TiePlaneEvery.undoSAAt ⟨0, 0, 0⟩ ++ APFOne.TiePlaneEvery.repBAt ⟨0, 0, 0⟩).filterMap
        (fun s => match s with | OneStep.make _ b => some b | _ => none)).count false = 2 ∧
    ((APFOne.TiePlaneEvery.undoSAAt ⟨1, 0, 0⟩ ++ APFOne.TiePlaneEvery.repBAt ⟨1, 0, 0⟩).filterMap
        (fun s => match s with | OneStep.make _ b => some b | _ => none)).count true = 2 ∧
    ((APFOne.TiePlaneEvery.undoSAAt ⟨1, 0, 0⟩ ++ APFOne.TiePlaneEvery.repBAt ⟨1, 0, 0⟩).filterMap
        (fun s => match s with | OneStep.make _ b => some b | _ => none)).count false = 2 := by
  decide

/-! ## 5. Different scales -/

theorem the_undoing_maps_at_the_two_class_places :
    APFOne.TiePlaneEvery.planeUndoMatAt ⟨0, 0, 0⟩ = !![-81920 - 61440 * I, 0; 0, -102400 * I] ∧
    APFOne.TiePlaneEvery.planeUndoMatAt ⟨1, 0, 0⟩ = !![-12800 * I, 0; 0, 10240 - 7680 * I] := by
  constructor
  · simp [APFOne.TiePlaneEvery.planeUndoMatAt, APFOne.TubeJoint.byClass, APFOne.TiePlane.planeUndoMat]
  · simp [APFOne.TiePlaneEvery.planeUndoMatAt, APFOne.TubeJoint.byClass]

theorem the_repeat_maps_at_the_two_class_places :
    APFOne.TiePlaneEvery.planeRepMatAt ⟨0, 0, 0⟩ = !![-2048 + 1536 * I, 0; 0, 2560 * I] ∧
    APFOne.TiePlaneEvery.planeRepMatAt ⟨1, 0, 0⟩ = !![2560 * I, 0; 0, 2048 + 1536 * I] := by
  constructor
  · simp [APFOne.TiePlaneEvery.planeRepMatAt, APFOne.TubeJoint.byClass, APFOne.TiePlane.planeRepMat]
  · simp [APFOne.TiePlaneEvery.planeRepMatAt, APFOne.TubeJoint.byClass]

theorem the_sizes_of_the_diagonal_entries :
    normSq (-81920 - 61440 * I) = 102400 ^ 2 ∧ normSq (-102400 * I) = 102400 ^ 2 ∧
    normSq (-12800 * I) = 12800 ^ 2 ∧ normSq (10240 - 7680 * I) = 12800 ^ 2 ∧
    normSq (-2048 + 1536 * I) = 2560 ^ 2 ∧ normSq (2560 * I) = 2560 ^ 2 ∧
    normSq (2048 + 1536 * I) = 2560 ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [normSq_apply] <;> norm_num

/-! ## 6. No normalization by these counts makes both undoing words isometries -/

theorem a_real_multiple_of_a_diagonal_map_that_is_an_isometry_has_its_first_entry_of_size_one
    (n : ℝ) (a b : ℂ) (h : ((n : ℂ) • !![a, 0; 0, b])ᴴ * ((n : ℂ) • !![a, 0; 0, b]) = 1) :
    n ^ 2 * normSq a = 1 := by
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at h00
  have h1 : ((normSq ((n : ℂ) * a) : ℝ) : ℂ) = 1 := by
    rw [normSq_eq_conj_mul_self]
    simpa [mul_comm, mul_left_comm, mul_assoc] using h00
  have h2 : normSq ((n : ℂ) * a) = 1 := by exact_mod_cast h1
  rw [normSq_mul, normSq_ofReal] at h2
  nlinarith [h2]

theorem no_normalization_by_these_counts_makes_both_undoing_words_isometries (N : ℕ → ℕ → ℕ → ℝ) :
    ¬ ((((N ((axesOf (APFOne.TiePlaneEvery.undoSAAt ⟨0, 0, 0⟩)).length +
            (axesOf (APFOne.TiePlaneEvery.repBAt ⟨0, 0, 0⟩)).length + 2 * (axesOf sixTickList).length)
          (((APFOne.TiePlaneEvery.undoSAAt ⟨0, 0, 0⟩ ++ APFOne.TiePlaneEvery.repBAt ⟨0, 0, 0⟩).filterMap
            (fun s => match s with | OneStep.make _ b => some b | _ => none)).count true)
          (((APFOne.TiePlaneEvery.undoSAAt ⟨0, 0, 0⟩ ++ APFOne.TiePlaneEvery.repBAt ⟨0, 0, 0⟩).filterMap
            (fun s => match s with | OneStep.make _ b => some b | _ => none)).count false) : ℝ) : ℂ) •
          APFOne.TiePlaneEvery.planeUndoMatAt ⟨0, 0, 0⟩)ᴴ *
        (((N ((axesOf (APFOne.TiePlaneEvery.undoSAAt ⟨0, 0, 0⟩)).length +
            (axesOf (APFOne.TiePlaneEvery.repBAt ⟨0, 0, 0⟩)).length + 2 * (axesOf sixTickList).length)
          (((APFOne.TiePlaneEvery.undoSAAt ⟨0, 0, 0⟩ ++ APFOne.TiePlaneEvery.repBAt ⟨0, 0, 0⟩).filterMap
            (fun s => match s with | OneStep.make _ b => some b | _ => none)).count true)
          (((APFOne.TiePlaneEvery.undoSAAt ⟨0, 0, 0⟩ ++ APFOne.TiePlaneEvery.repBAt ⟨0, 0, 0⟩).filterMap
            (fun s => match s with | OneStep.make _ b => some b | _ => none)).count false) : ℝ) : ℂ) •
          APFOne.TiePlaneEvery.planeUndoMatAt ⟨0, 0, 0⟩) = 1 ∧
      (((N ((axesOf (APFOne.TiePlaneEvery.undoSAAt ⟨1, 0, 0⟩)).length +
            (axesOf (APFOne.TiePlaneEvery.repBAt ⟨1, 0, 0⟩)).length + 2 * (axesOf sixTickList).length)
          (((APFOne.TiePlaneEvery.undoSAAt ⟨1, 0, 0⟩ ++ APFOne.TiePlaneEvery.repBAt ⟨1, 0, 0⟩).filterMap
            (fun s => match s with | OneStep.make _ b => some b | _ => none)).count true)
          (((APFOne.TiePlaneEvery.undoSAAt ⟨1, 0, 0⟩ ++ APFOne.TiePlaneEvery.repBAt ⟨1, 0, 0⟩).filterMap
            (fun s => match s with | OneStep.make _ b => some b | _ => none)).count false) : ℝ) : ℂ) •
          APFOne.TiePlaneEvery.planeUndoMatAt ⟨1, 0, 0⟩)ᴴ *
        (((N ((axesOf (APFOne.TiePlaneEvery.undoSAAt ⟨1, 0, 0⟩)).length +
            (axesOf (APFOne.TiePlaneEvery.repBAt ⟨1, 0, 0⟩)).length + 2 * (axesOf sixTickList).length)
          (((APFOne.TiePlaneEvery.undoSAAt ⟨1, 0, 0⟩ ++ APFOne.TiePlaneEvery.repBAt ⟨1, 0, 0⟩).filterMap
            (fun s => match s with | OneStep.make _ b => some b | _ => none)).count true)
          (((APFOne.TiePlaneEvery.undoSAAt ⟨1, 0, 0⟩ ++ APFOne.TiePlaneEvery.repBAt ⟨1, 0, 0⟩).filterMap
            (fun s => match s with | OneStep.make _ b => some b | _ => none)).count false) : ℝ) : ℂ) •
          APFOne.TiePlaneEvery.planeUndoMatAt ⟨1, 0, 0⟩) = 1) := by
  rintro ⟨h0, h1⟩
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := at_two_class_places_the_undoing_lists_have_the_same_ticks_and_makings
  obtain ⟨u0, u1⟩ := the_undoing_maps_at_the_two_class_places
  rw [c3, c4, u0, the_plane_undoings_closed_list_has_thirty_six_ticks_at_every_place,
    the_plane_repeats_second_list_has_twenty_four_ticks_at_every_place, six_ticks_have_six_ticks] at h0
  rw [c5, c6, u1, the_plane_undoings_closed_list_has_thirty_six_ticks_at_every_place,
    the_plane_repeats_second_list_has_twenty_four_ticks_at_every_place, six_ticks_have_six_ticks] at h1
  have e0 := a_real_multiple_of_a_diagonal_map_that_is_an_isometry_has_its_first_entry_of_size_one _ _ _ h0
  have e1 := a_real_multiple_of_a_diagonal_map_that_is_an_isometry_has_its_first_entry_of_size_one _ _ _ h1
  obtain ⟨s1, -, s3, -⟩ := the_sizes_of_the_diagonal_entries
  rw [s1] at e0
  rw [s3] at e1
  nlinarith [e0, e1]

/-! ## 7 to 9. A Gaussian number over a power of two of size one is a power of i -/

theorem two_squares_summing_to_a_power_of_four (k : ℕ) :
    ∀ a b : ℤ, a ^ 2 + b ^ 2 = 4 ^ k →
      (a = 0 ∧ (b = 2 ^ k ∨ b = -2 ^ k)) ∨ (b = 0 ∧ (a = 2 ^ k ∨ a = -2 ^ k)) := by
  induction k with
  | zero =>
    intro a b h
    simp only [pow_zero] at h ⊢
    have ha : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
    have hb : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
    have ha1 : -1 ≤ a := by nlinarith
    have ha2 : a ≤ 1 := by nlinarith
    have hb1 : -1 ≤ b := by nlinarith
    have hb2 : b ≤ 1 := by nlinarith
    interval_cases a <;> interval_cases b <;> simp_all
  | succ k ih =>
    intro a b h
    obtain ⟨m, hm | hm⟩ := Int.even_or_odd' a <;> obtain ⟨n, hn | hn⟩ := Int.even_or_odd' b <;> subst hm hn
    · have h' : m ^ 2 + n ^ 2 = 4 ^ k := by
        have : (4 : ℤ) ^ (k + 1) = 4 * 4 ^ k := by ring
        rw [this] at h
        nlinarith [h]
      rcases ih m n h' with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · left; subst h1 h2; refine ⟨by ring, Or.inl (by ring)⟩
      · left; subst h1 h2; refine ⟨by ring, Or.inr (by ring)⟩
      · right; subst h1 h2; refine ⟨by ring, Or.inl (by ring)⟩
      · right; subst h1 h2; refine ⟨by ring, Or.inr (by ring)⟩
    · exfalso
      have h' : 4 * (m ^ 2 + n ^ 2 + n) + 1 = 4 * 4 ^ k := by linear_combination h
      generalize m ^ 2 + n ^ 2 + n = X at h'
      generalize (4 : ℤ) ^ k = Y at h'
      omega
    · exfalso
      have h' : 4 * (m ^ 2 + m + n ^ 2) + 1 = 4 * 4 ^ k := by linear_combination h
      generalize m ^ 2 + m + n ^ 2 = X at h'
      generalize (4 : ℤ) ^ k = Y at h'
      omega
    · exfalso
      have h' : 4 * (m ^ 2 + m + n ^ 2 + n) + 2 = 4 * 4 ^ k := by linear_combination h
      generalize m ^ 2 + m + n ^ 2 + n = X at h'
      generalize (4 : ℤ) ^ k = Y at h'
      omega

theorem a_gaussian_number_over_a_power_of_two_of_size_one_is_a_power_of_i (a b : ℤ) (k : ℕ)
    (h : normSq ((((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * I) / (2 : ℂ) ^ k) = 1) :
    (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * I) / (2 : ℂ) ^ k = 1 ∨
    (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * I) / (2 : ℂ) ^ k = I ∨
    (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * I) / (2 : ℂ) ^ k = -1 ∨
    (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * I) / (2 : ℂ) ^ k = -I := by
  have h2 : (2 : ℂ) ^ k = (((2 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  rw [normSq_div, normSq_add_mul_I, h2, normSq_ofReal] at h
  have hsq : ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) = (4 : ℝ) ^ k := by
    have hne : (2 : ℝ) ^ k * 2 ^ k ≠ 0 := by positivity
    field_simp at h
    have : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
    linarith [h, this]
  have hz : a ^ 2 + b ^ 2 = 4 ^ k := by exact_mod_cast hsq
  have hne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
  rcases two_squares_summing_to_a_power_of_four k a b hz with ⟨ha, hb | hb⟩ | ⟨hb, ha | ha⟩
  · right; left; subst ha hb; field_simp; push_cast; ring
  · right; right; right; subst ha hb; field_simp; push_cast; ring
  · left; subst ha hb; field_simp; push_cast; ring
  · right; right; left; subst ha hb; field_simp; push_cast; ring

theorem such_a_number_has_fourth_power_one (a b : ℤ) (k : ℕ)
    (h : normSq ((((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * I) / (2 : ℂ) ^ k) = 1) :
    ((((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * I) / (2 : ℂ) ^ k) ^ 4 = 1 := by
  rcases a_gaussian_number_over_a_power_of_two_of_size_one_is_a_power_of_i a b k h with e | e | e | e <;>
    rw [e] <;> ring_nf <;> simp

theorem three_plus_four_i_over_five_is_no_gaussian_number_over_a_power_of_two :
    normSq ((3 + 4 * I) / 5) = 1 ∧
    ¬ ∃ a b : ℤ, ∃ k : ℕ, (3 + 4 * I) / 5 = (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * I) / (2 : ℂ) ^ k := by
  have hn : normSq ((3 + 4 * I) / 5) = 1 := by
    rw [normSq_div]
    simp [normSq_apply]
    norm_num
  refine ⟨hn, ?_⟩
  rintro ⟨a, b, k, e⟩
  rw [e] at hn
  have hre : ((3 + 4 * I) / 5 : ℂ).re = 3 / 5 := by simp
  rcases a_gaussian_number_over_a_power_of_two_of_size_one_is_a_power_of_i a b k hn with f | f | f | f <;>
    rw [← e] at f <;> rw [f] at hre <;> norm_num at hre

end APFOne.ScaleFacts
