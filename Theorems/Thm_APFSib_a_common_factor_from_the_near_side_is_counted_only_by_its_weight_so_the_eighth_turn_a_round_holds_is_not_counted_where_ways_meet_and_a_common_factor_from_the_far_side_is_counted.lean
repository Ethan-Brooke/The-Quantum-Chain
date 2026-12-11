/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-06; not gated, not reviewed)
name: APFSib_a_common_factor_from_the_near_side_is_counted_only_by_its_weight_so_the_eighth_turn_a_round_holds_is_not_counted_where_ways_meet_and_a_common_factor_from_the_far_side_is_counted
title: A common factor from the near side is counted only by its weight. So the eighth turn that a round
 holds between the rule and the world of marks is not counted where ways meet, one at a time or two at a
 time; a common factor from the far side is counted
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-06 06:50 Pacific: "Yes", to this seat's Next line:
 to type the by-hand point, that a factor common to every way each round is unseen wherever ways meet,
 which decides convention or defect. A direction; not a ruling. Claimed in MSG 172, 06:54.
 ON FILE, imported and not changed. This seat's row 440: three records of the rule on a field laid on the
 first axis are one round of the mended world laid on the first axis, and that round is three mended ticks
 times two-and-two-units from the near side. The builder's the_one_axis_table_keeps_every_pair_number,
 November: one record of the table in place keeps every pair number, fourfold.
 ON FILE, named and not repeated. The builder's qmul_weight, November: the weight of a product is the
 product of the weights; so a common factor is counted, one at a time, only by its weight, and the knock,
 whose weight is one, not at all. His definition of the pair number of two patterns, on the ruling of 19
 November 09:56: only numbers at the same heading are multiplied together, the mirror of the first times
 the second. The author's ruling of 19 November 09:43: where ways that keep no record meet, what is counted
 is the ways one at a time and two at a time. This seat's files of 5 December, 23:09 and 23:24: the rule's
 round in place is eight times every field; no laying removes the eighth turn; a way of the rule, corner
 by corner. This seat's files of 27 November and 3 December: six turns are eight times the common knock.
 Searched for and not found on file: the pair number of two numbers under one common factor, from either
 side; the pair number or the weight of a laid pattern under a common factor.
status: PROVED. Arithmetic on the grid's numbers, the builder's weight and pair number, his table and field
 record, and this seat's mended world. No definition is added.
statement: in words. The pair number of two numbers is the mirror of the first times the second.
 1. FROM THE NEAR SIDE, ONLY THE WEIGHT. The pair number of two numbers, each multiplied from the near side
    by one and the same number, is their pair number times that number's weight.
 2. FROM THE FAR SIDE, IT IS COUNTED. The pair number of two numbers, each multiplied from the far side by
    one number, is their pair number with that number's mirror before it and the number after it; and for
    one-and-the-unit that is not the pair number times its weight.
 3. ON A FIELD LAID ON THE FIRST AXIS. The pair number over the six headings of two laid numbers, each
    multiplied from the near side by one number on the first heading, is their pair number times that
    number's weight; and so is the weight over the six headings.
 4. THE RULE'S ROUND AGAINST THREE TICKS OF THE WORLD OF MARKS. For any two fields laid on the first axis
    and any place, the pair number that three records of the rule give is eight times the pair number that
    three mended ticks give, laid; and the weight is eight times.
 5. TWO ROUNDS IN PLACE, IN BOTH WORLDS, ARE COUNTED ONLY AS A SIZE. Six turns of the world of marks give
    every pair number sixty-four times. Six records of the rule's table give every pair number over the
    six headings four thousand and ninety-six times.
note: What it shows. As far as what is counted where ways meet goes, one at a time and two at a time, the
 world of marks and the rule laid on the six headings differ by one plain size each round and by nothing
 else: the eighth turn is not counted (1, 3, 4). In both, two rounds in place change nothing that is counted
 but a size (5); that in one of them the number comes back knocked is not counted either, the knock's
 weight being one. So the difference found on 5 December is a convention as far as the count goes.
 WHAT IT DOES NOT SHOW. That nothing else sees it: something set against a thing that does not go round, or
 a count other than the builder's weight and pair number. More than one round at a time for a field that
 moves; row 440 has any count of rounds, and the weights then multiply. Fields laid on the other axes. That
 the pair number is what the ledger counts; it is the builder's definition on two rulings. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No
 claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_OneAxisRule
import Definitions.Def_APFPaper6_MarkAndMaking
import Definitions.Def_APFSib_TheWorldOfMarksWithTheTurnMended
import Theorems.Thm_APFPaper6_long_waves_under_the_one_axis_rule
import Theorems.Thm_APFSib_with_the_turn_mended_the_tick_of_the_world_of_marks_is_the_rules_record_onto_each_of_the_three_axes_round_after_round_and_the_links_go_round_with_it_from_the_near_side
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.ACommonFactorIsCountedByItsWeight

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.MarkGrid APFSib.MendedMarks

/-- **1. From the near side, only the weight.** -/
theorem the_pair_number_of_two_numbers_each_times_one_number_from_the_near_side_is_their_pair_number_times_that_numbers_weight
    (c x y : Num4) :
    qmul (qconj (qmul c x)) (qmul c y) = nscale (weight c) (qmul (qconj x) y) := by
  ext <;> simp only [qmul, qconj, nscale, weight] <;> ring

/-- **2. From the far side, it is counted.** -/
theorem the_pair_number_of_two_numbers_each_times_one_number_from_the_far_side_has_that_number_on_both_sides_of_it_and_is_not_their_pair_number_times_its_weight
    (u x y : Num4) :
    qmul (qconj (qmul x u)) (qmul y u) = qmul (qconj u) (qmul (qmul (qconj x) y) u) ∧
      qmul (qconj (qmul ⟨1, 0, 0, 0⟩ ⟨1, 1, 0, 0⟩)) (qmul ⟨0, 0, 1, 0⟩ ⟨1, 1, 0, 0⟩) ≠
        nscale (weight ⟨1, 1, 0, 0⟩) (qmul (qconj ⟨1, 0, 0, 0⟩) ⟨0, 0, 1, 0⟩) := by
  refine ⟨?_, ?_⟩
  · ext <;> simp only [qmul, qconj] <;> ring
  · intro h
    have e := congrArg Num4.y h
    norm_num [qmul, qconj, nscale, weight] at e

/-- **3. On a field laid on the first axis.** -/
theorem on_numbers_laid_on_the_first_axis_a_common_near_factor_on_the_first_heading_is_counted_over_the_six_headings_only_by_its_weight
    (s t : ℤ) (a b : Num4) :
    h6pair (laidFirst (qmul ⟨s, t, 0, 0⟩ a)) (laidFirst (qmul ⟨s, t, 0, 0⟩ b)) =
        nscale (weight ⟨s, t, 0, 0⟩) (h6pair (laidFirst a) (laidFirst b)) ∧
      h6weight (laidFirst (qmul ⟨s, t, 0, 0⟩ a)) = weight ⟨s, t, 0, 0⟩ * h6weight (laidFirst a) := by
  refine ⟨?_, ?_⟩
  · ext <;> simp only [h6pair, laidFirst, onFirstAxis, qmul, qconj, nadd, nscale, weight] <;> ring
  · simp only [h6weight, laidFirst, onFirstAxis, qmul, weight]
    ring

/-- **4. The rule's round against three ticks of the world of marks.** -/
theorem what_three_records_of_the_rule_give_on_two_laid_fields_is_counted_as_what_three_mended_ticks_give_eightfold
    (ψ φ : V3 → Num4) (p : V3) :
    h6pair (fieldStep3N (fieldStep3N (fieldStep3N (fun p => laidFirst (ψ p)))) p)
          (fieldStep3N (fieldStep3N (fieldStep3N (fun p => laidFirst (φ p)))) p) =
        nscale 8 (h6pair (laidFirst (tickM 0 (tickM 2 (tickM 1 ψ)) p))
          (laidFirst (tickM 0 (tickM 2 (tickM 1 φ)) p))) ∧
      h6weight (fieldStep3N (fieldStep3N (fieldStep3N (fun p => laidFirst (ψ p)))) p) =
        8 * h6weight (laidFirst (tickM 0 (tickM 2 (tickM 1 ψ)) p)) := by
  have w : weight ⟨2, 2, 0, 0⟩ = 8 := by norm_num [weight]
  rw [APFSib.TheMendedWorldOfMarks.three_records_of_the_rule_on_a_field_laid_on_the_first_axis_are_one_round_of_the_mended_world_laid_on_the_first_axis
      ψ,
    APFSib.TheMendedWorldOfMarks.three_records_of_the_rule_on_a_field_laid_on_the_first_axis_are_one_round_of_the_mended_world_laid_on_the_first_axis
      φ]
  simp only [roundM]
  rw [(on_numbers_laid_on_the_first_axis_a_common_near_factor_on_the_first_heading_is_counted_over_the_six_headings_only_by_its_weight
      2 2 _ _).1,
    (on_numbers_laid_on_the_first_axis_a_common_near_factor_on_the_first_heading_is_counted_over_the_six_headings_only_by_its_weight
      2 2 _ (tickM 0 (tickM 2 (tickM 1 ψ)) p)).2, w]
  exact ⟨rfl, rfl⟩

/-- **5. Two rounds in place, in both worlds, are counted only as a size.** -/
theorem two_rounds_in_place_are_counted_only_as_a_size_in_the_world_of_marks_and_in_the_rule
    (x y : Num4) (X Y : Headings6) :
    qmul (qconj (relay (relay (relay (relay (relay (relay x)))))))
          (relay (relay (relay (relay (relay (relay y)))))) =
        nscale 64 (qmul (qconj x) y) ∧
      h6pair (tableStep3N (tableStep3N (tableStep3N (tableStep3N (tableStep3N (tableStep3N X))))))
          (tableStep3N (tableStep3N (tableStep3N (tableStep3N (tableStep3N (tableStep3N Y)))))) =
        nscale 4096 (h6pair X Y) := by
  refine ⟨?_, ?_⟩
  · have six : ∀ q : Num4, relay (relay (relay (relay (relay (relay q))))) = qmul ⟨0, 8, 0, 0⟩ q :=
      fun q => by ext <;> simp only [relay, qmul] <;> ring
    rw [six x, six y,
      the_pair_number_of_two_numbers_each_times_one_number_from_the_near_side_is_their_pair_number_times_that_numbers_weight]
    have w : weight ⟨0, 8, 0, 0⟩ = 64 := by norm_num [weight]
    rw [w]
  · rw [the_one_axis_table_keeps_every_pair_number, the_one_axis_table_keeps_every_pair_number,
      the_one_axis_table_keeps_every_pair_number, the_one_axis_table_keeps_every_pair_number,
      the_one_axis_table_keeps_every_pair_number, the_one_axis_table_keeps_every_pair_number]
    ext <;> simp only [nscale] <;> ring

end APFSib.ACommonFactorIsCountedByItsWeight
