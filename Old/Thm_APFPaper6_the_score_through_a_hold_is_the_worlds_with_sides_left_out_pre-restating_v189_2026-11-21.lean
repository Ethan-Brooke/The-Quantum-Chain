/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_score_through_a_hold_is_the_worlds_with_sides_left_out
title: K2's profile after a hold is the profile of the turned pair once sides are left out; with sides counted the world's score is never larger in size, and its square is the score of the weights and the parts taken two at a time
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The pull-back seat's Def_APFPaper5_K2_HoldScore (heldAfter, holdScore), carried
 in pass 83 with its bytes unchanged; its memo of pass 50, section 4, on sides (a search excerpt). Paper 5
 Supplement v7.33:396-420. This seat's files of pass 83. The other seat's record of the author's ruling
 of 2026-11-19 09:43 HST (ways one at a time and two at a time), as cited in this seat's status page.
status: PROVED of SUPPLIED data. Which reading of a joined pair K2's score is said of is this seat's
 choice here: the eight parts with their sides left out. Pass 83 fed it the parts with their sides.
consumes_inputs: none.
statement:
 - (a_reading_that_leaves_sides_out_goes_with_the_rearrangement) for any reading of the eight parts that
   is the same for a number and the number turned over, K2's profile after the hold is the profile of
   the turned pair. So are (the_sizes_after_the_hold_are_the_sizes_of_the_turned_pair,
   the_weights_after_the_hold_are_the_weights_of_the_turned_pair).
 - (the_score_through_the_hold_is_the_score_of_the_turned_pair_with_sides_left_out) K2's score through
   the hold, for any table, is the table's form at the turned pair, sides left out.
 - (two_holds_leave_every_profile_as_it_was) two holds leave every profile as it was, though two turns
   turn every part over.
 - (the_form_of_the_table_of_the_weight_at_the_sizes_is_the_weight) the form of the weight's table at the
   sizes is the weight.
 - (with_sides_counted_the_score_is_never_larger_in_size,
   where_no_two_parts_pull_against_each_other_the_two_scores_agree) the world's score with sides is at
   most the score of the sizes, in size; they agree where every product of matching parts is on one side.
 - (the_square_of_a_sum_is_the_squares_and_the_terms_two_at_a_time,
   the_square_of_the_score_with_sides_is_the_score_of_the_weights_and_the_parts_two_at_a_time) the square
   of the score with sides is the score of the weights, and the parts taken two at a time.
 - (the_score_against_a_pair_wholly_on_one_part, on_a_pair_wholly_on_one_part_the_square_is_the_score_of_
   the_weights, on_a_pair_wholly_on_one_part_the_size_is_the_score_of_the_sizes) against a pair wholly on
   one part the terms two at a time are nothing, and the two scores agree.
not claimed: that the sizes, or the weights, are what a record holds. That an interface counts one score
 or the other. That the terms two at a time are what the ruling of 09:43 HST speaks of: they have the
 same form one level down. No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper6_PartsWithoutSides
import Theorems.Thm_APFPaper6_the_turn_in_place_is_a_hold_as_the_spine_defines_one
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
open APFPaper5.K1 APFPaper5.K2

namespace APFPaper6.TurnRule3

/-- For any reading of the parts that is the same for a number and the number turned over, K2's profile
after the hold is the profile of the turned pair. -/
theorem a_reading_that_leaves_sides_out_goes_with_the_rearrangement (f : ℝ → ℝ)
    (hf : ∀ t, f (-t) = f t) (ψ : Num4 × Num4) :
    heldAfter (turnPerm : Fin 8 → Fin 8) (partsRead f ψ) = partsRead f (pairTurnInPlace ψ) := by
  funext i
  show f (partsReal ψ (turnPerm i)) = f (partsReal (pairTurnInPlace ψ) i)
  unfold partsReal
  rw [each_part_after_the_turn_is_one_part_before_on_one_side_or_the_other]
  cases turnFlip i
  · simp
  · simp [hf]

/-- The sizes after the hold are the sizes of the turned pair. -/
theorem the_sizes_after_the_hold_are_the_sizes_of_the_turned_pair (ψ : Num4 × Num4) :
    heldAfter (turnPerm : Fin 8 → Fin 8) (sizesReal ψ) = sizesReal (pairTurnInPlace ψ) :=
  a_reading_that_leaves_sides_out_goes_with_the_rearrangement _ (fun t => abs_neg t) ψ

/-- The weights after the hold are the weights of the turned pair. -/
theorem the_weights_after_the_hold_are_the_weights_of_the_turned_pair (ψ : Num4 × Num4) :
    heldAfter (turnPerm : Fin 8 → Fin 8) (weightsReal ψ) = weightsReal (pairTurnInPlace ψ) :=
  a_reading_that_leaves_sides_out_goes_with_the_rearrangement _ (fun t => by ring) ψ

/-- K2's score through the hold, for any table and any reading that leaves sides out, is the table's form
at the turned pair. -/
theorem the_score_through_the_hold_is_the_score_of_the_turned_pair_with_sides_left_out
    (G : Fin 8 → Fin 8 → ℝ) (f : ℝ → ℝ) (hf : ∀ t, f (-t) = f t) (ψ φ : Num4 × Num4) :
    holdScore G (turnPerm : Fin 8 → Fin 8) (partsRead f ψ) (partsRead f φ) =
      tableForm G (partsRead f (pairTurnInPlace ψ)) (partsRead f φ) := by
  unfold holdScore
  rw [a_reading_that_leaves_sides_out_goes_with_the_rearrangement f hf]

/-- Two holds leave every profile as it was. -/
theorem two_holds_leave_every_profile_as_it_was (x : Fin 8 → ℝ) :
    heldAfter (turnPerm : Fin 8 → Fin 8) (heldAfter (turnPerm : Fin 8 → Fin 8) x) = x := by
  funext i
  show x (turnPerm (turnPerm i)) = x i
  have h : ∀ j : Fin 8, turnPerm (turnPerm j) = j := by decide
  rw [h]

/-- The form of the table of the weight at the sizes of a pair is the weight of the pair. -/
theorem the_form_of_the_table_of_the_weight_at_the_sizes_is_the_weight (ψ : Num4 × Num4) :
    tableForm weightTable (sizesReal ψ) (sizesReal ψ) = ((weight ψ.1 + weight ψ.2 : ℤ) : ℝ) := by
  rw [the_table_of_the_weight_scores_part_by_part, Fin.sum_univ_eight]
  simp [sizesReal, partsRead, partsReal, pairPart, weight]
  ring

/-- With sides counted, the score of two pairs is never larger in size than the score of their sizes. -/
theorem with_sides_counted_the_score_is_never_larger_in_size (ψ φ : Num4 × Num4) :
    |tableForm weightTable (partsReal ψ) (partsReal φ)| ≤
      tableForm weightTable (sizesReal ψ) (sizesReal φ) := by
  rw [the_table_of_the_weight_scores_part_by_part, the_table_of_the_weight_scores_part_by_part]
  calc |∑ i, partsReal ψ i * partsReal φ i|
      ≤ ∑ i, |partsReal ψ i * partsReal φ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, sizesReal ψ i * sizesReal φ i := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [sizesReal, partsRead, abs_mul]

/-- Where every product of matching parts is on one side, the two scores agree. -/
theorem where_no_two_parts_pull_against_each_other_the_two_scores_agree (ψ φ : Num4 × Num4)
    (h : ∀ i, 0 ≤ partsReal ψ i * partsReal φ i) :
    tableForm weightTable (partsReal ψ) (partsReal φ) =
      tableForm weightTable (sizesReal ψ) (sizesReal φ) := by
  rw [the_table_of_the_weight_scores_part_by_part, the_table_of_the_weight_scores_part_by_part]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  show partsReal ψ i * partsReal φ i = |partsReal ψ i| * |partsReal φ i|
  rw [← abs_mul, abs_of_nonneg (h i)]

/-- The square of a sum of eight numbers is their squares, and the numbers taken two at a time. -/
theorem the_square_of_a_sum_is_the_squares_and_the_terms_two_at_a_time (t : Fin 8 → ℝ) :
    (∑ i, t i) ^ 2 = ∑ i, t i ^ 2 + ∑ i, ∑ j, (if i = j then 0 else t i * t j) := by
  simp [Fin.sum_univ_eight]
  ring

/-- The square of the score with sides is the score of the weights, and the parts taken two at a time. -/
theorem the_square_of_the_score_with_sides_is_the_score_of_the_weights_and_the_parts_two_at_a_time
    (ψ φ : Num4 × Num4) :
    tableForm weightTable (partsReal ψ) (partsReal φ) ^ 2 =
      tableForm weightTable (weightsReal ψ) (weightsReal φ) +
        ∑ i, ∑ j, (if i = j then 0 else
          (partsReal ψ i * partsReal φ i) * (partsReal ψ j * partsReal φ j)) := by
  rw [the_table_of_the_weight_scores_part_by_part, the_table_of_the_weight_scores_part_by_part,
    the_square_of_a_sum_is_the_squares_and_the_terms_two_at_a_time]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  show (partsReal ψ i * partsReal φ i) ^ 2 = partsReal ψ i ^ 2 * partsReal φ i ^ 2
  ring

/-- Against a pair wholly on one part, the score with sides is the product of the two matching parts. -/
theorem the_score_against_a_pair_wholly_on_one_part (ψ φ : Num4 × Num4) (k : Fin 8)
    (hφ : ∀ i, i ≠ k → partsReal φ i = 0) :
    tableForm weightTable (partsReal ψ) (partsReal φ) = partsReal ψ k * partsReal φ k := by
  rw [the_table_of_the_weight_scores_part_by_part]
  refine Finset.sum_eq_single k (fun i _ hi => ?_) (fun hk => absurd (Finset.mem_univ k) hk)
  rw [hφ i hi, mul_zero]

/-- Against a pair wholly on one part, the square of the score with sides is the score of the weights. -/
theorem on_a_pair_wholly_on_one_part_the_square_is_the_score_of_the_weights (ψ φ : Num4 × Num4)
    (k : Fin 8) (hφ : ∀ i, i ≠ k → partsReal φ i = 0) :
    tableForm weightTable (partsReal ψ) (partsReal φ) ^ 2 =
      tableForm weightTable (weightsReal ψ) (weightsReal φ) := by
  rw [the_score_against_a_pair_wholly_on_one_part ψ φ k hφ,
    the_table_of_the_weight_scores_part_by_part]
  symm
  rw [Finset.sum_eq_single k (fun i _ hi => ?_) (fun hk => absurd (Finset.mem_univ k) hk)]
  · show partsReal ψ k ^ 2 * partsReal φ k ^ 2 = (partsReal ψ k * partsReal φ k) ^ 2
    ring
  · show partsReal ψ i ^ 2 * partsReal φ i ^ 2 = 0
    rw [hφ i hi]
    ring

/-- Against a pair wholly on one part, the size of the score with sides is the score of the sizes. -/
theorem on_a_pair_wholly_on_one_part_the_size_is_the_score_of_the_sizes (ψ φ : Num4 × Num4)
    (k : Fin 8) (hφ : ∀ i, i ≠ k → partsReal φ i = 0) :
    |tableForm weightTable (partsReal ψ) (partsReal φ)| =
      tableForm weightTable (sizesReal ψ) (sizesReal φ) := by
  rw [the_score_against_a_pair_wholly_on_one_part ψ φ k hφ,
    the_table_of_the_weight_scores_part_by_part]
  symm
  rw [Finset.sum_eq_single k (fun i _ hi => ?_) (fun hk => absurd (Finset.mem_univ k) hk)]
  · show |partsReal ψ k| * |partsReal φ k| = |partsReal ψ k * partsReal φ k|
    rw [abs_mul]
  · show |partsReal ψ i| * |partsReal φ i| = 0
    rw [hφ i hi, abs_zero, mul_zero]

end APFPaper6.TurnRule3
