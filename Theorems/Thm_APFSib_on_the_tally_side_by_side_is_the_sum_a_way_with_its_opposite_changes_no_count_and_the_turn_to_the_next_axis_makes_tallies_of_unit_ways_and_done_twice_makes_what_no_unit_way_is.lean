/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_on_the_tally_side_by_side_is_the_sum_a_way_with_its_opposite_changes_no_count_and_the_turn_to_the_next_axis_makes_tallies_of_unit_ways_and_done_twice_makes_what_no_unit_way_is
title: On the question of where the sum comes from
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The files imported below, and the author's word named in the page of 2026-12-03 that
 carries this file.
status: PROVED as stated, each theorem on the hypotheses it names. Built at this seat with no message. Nothing
 is derived from the inputs.
statement: in words. This seat's tally of 1 December is SUPPLIED, by its own header: that a place holds a tally
 of unit ways, and that a score is summed over pairs, were chosen there as a reading to be tested. Neither is
 derived, and in the calculus of the mark as typed two marks beside each other are one. This file does not
 change that. What it types, on the tally. 1. Side by side is the sum: the number of two tallies put together is
 their numbers added. 2. Two tallies side by side are told from two others by no count, where the numbers have
 one sum. 3. Beside any tally, a way with its opposite changes no count. That is the cancelling. So on the
 tally, adding and cancelling are theorems about what a count can tell. What it types, on where tallies come
 from in the grid world. 4. The builder's turn to the next axis takes the number of a unit way on the first
 heading to that way on both headings, and one on the second heading to two knocked ways, one on each heading.
 5. Done twice on a unit way's number, it gives the number of no unit way. 6. It takes the number of every tally
 to the number of a tally. So unit ways alone are not closed under the grid world's own turn to the next axis,
 and tallies are. What is supplied for the sum is then that turn's form, which is the builder's definition of
 Paper 6, and that the turn acts on what is held as on a number.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_score_of_two_tallies_of_unit_ways_summed_over_pairs_is_the_product_of_their_numbers_part_by_part_with_itself_it_is_the_weight_and_the_number_is_all_that_the_score_can_tell
import Definitions.Def_APFPaper6_MarkAndMaking

set_option autoImplicit false

namespace APFSib.TallySum

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFMark.Inside APFSib.UnitWays APFSib.TallyThm

/-- 1. Side by side is the sum. -/
theorem the_number_of_two_tallies_side_by_side_is_the_sum_of_their_numbers (n n' : Tally) :
    numT (fun w => n w + n' w) = nadd (numT n) (numT n') := by
  ext <;> simp [numT, nadd, add_mul, Finset.sum_add_distrib]

/-- 2. Two tallies side by side are told from two others by no count, where the numbers have one sum. -/
theorem two_tallies_side_by_side_are_told_from_two_others_by_no_count_where_the_numbers_have_one_sum
    (a b c d : Tally) (h : nadd (numT a) (numT b) = nadd (numT c) (numT d)) (m : Tally) :
    scoreT (fun w => a w + b w) m = scoreT (fun w => c w + d w) m := by
  apply tallies_with_one_number_score_alike
  rw [the_number_of_two_tallies_side_by_side_is_the_sum_of_their_numbers,
    the_number_of_two_tallies_side_by_side_is_the_sum_of_their_numbers, h]

/-- 3. Beside any tally, a way with its opposite changes no count. -/
theorem beside_any_tally_a_way_with_its_opposite_changes_no_count (n : Tally) (w : UWay) (m : Tally) :
    scoreT (fun v => n v + (single w v + single (oppU w) v)) m = scoreT n m := by
  apply tallies_with_one_number_score_alike
  rw [the_number_of_two_tallies_side_by_side_is_the_sum_of_their_numbers,
    a_way_tallied_with_its_opposite_has_number_nought]
  ext <;> simp [nadd]

/-- 4. The turn to the next axis takes a unit way on the first heading to that way on both headings, and
one on the second heading to two knocked ways, one on each heading. -/
theorem the_turn_to_the_next_axis_of_a_unit_ways_number_is_the_number_of_a_tally_of_one_way_on_each_heading
    (b1 b2 : Bool) :
    relay (numU (true, b1, b2)) =
        numT (fun v => single (true, b1, b2) v + single (false, b1, b2) v) ∧
    relay (numU (false, b1, b2)) =
        numT (fun v => single (true, !b2, b1) v + single (false, b2, !b1) v) := by
  constructor
  · rw [the_number_of_two_tallies_side_by_side_is_the_sum_of_their_numbers, numT_single, numT_single]
    cases b1 <;> cases b2 <;> simp [relay, numU, nadd, signZ]
  · rw [the_number_of_two_tallies_side_by_side_is_the_sum_of_their_numbers, numT_single, numT_single]
    cases b1 <;> cases b2 <;> simp [relay, numU, nadd, signZ]

/-- 5. Done twice on a unit way's number, the turn to the next axis gives the number of no unit way. -/
theorem the_turn_to_the_next_axis_done_twice_on_a_unit_ways_number_is_the_number_of_no_unit_way
    (w w' : UWay) : relay (relay (numU w)) ≠ numU w' := by
  obtain ⟨h, b1, b2⟩ := w
  obtain ⟨h', c1, c2⟩ := w'
  cases h <;> cases b1 <;> cases b2 <;> cases h' <;> cases c1 <;> cases c2 <;>
    simp [relay, numU, signZ]

/-- 6. The turn to the next axis takes the number of every tally to the number of a tally. -/
theorem the_turn_to_the_next_axis_takes_the_number_of_every_tally_to_the_number_of_a_tally (n : Tally) :
    ∃ m : Tally, numT m = relay (numT n) := by
  rw [the_numbers_of_tallies_are_those_whose_two_parts_on_each_heading_add_to_an_even_number]
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ :=
    (the_numbers_of_tallies_are_those_whose_two_parts_on_each_heading_add_to_an_even_number
      (numT n)).mp ⟨n, rfl⟩
  constructor
  · exact ⟨a + b - (numT n).z, by simp only [relay]; omega⟩
  · exact ⟨a - b + (numT n).z, by simp only [relay]; omega⟩

end APFSib.TallySum
