/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_where_the_count_is_the_weight_what_a_number_and_its_mirror_count_together_beyond_each_alone_is_the_first_part_of_the_number_done_twice_so_two_counts_read_the_turn_of_tied_walks
title: What reads the turn between two walks that tie in cost. Where the count is a multiple of the weight, what
 a number and its mirror count together, beyond what each counts alone, is twice that multiple times the first
 part of the number done twice; with the knock of its mirror it is the second part; with itself it is the
 weight; with its knock it is nought; and with its plain reverse it is the weight turned over, with nothing of
 the turn. So two counts of ways two at a time tell the number done twice, which over the weight is the turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-04 13:47 Pacific: "proceed", to this seat's next step: to look for what
 reads the turn between two tied walks, starting from the makings on file. A direction, NOT a ruling. His
 ruling of 2026-11-19 09:43 HST (what is counted is the ways one at a time and two at a time), by the pull-back
 seat's record. The builder's file of 2026-11-20
 (Thm_APFPaper6_numbers_add_where_ways_meet_from_what_is_counted_one_and_two_at_a_time): the two parts of a
 collection's number are read as what it counts with two fixed collections beyond what each counts alone, and
 where numbers add and the count is the two squares those conditions hold. That the count is a multiple of the
 weight is on file under named conditions and is a HYPOTHESIS here: the builder's files under K1's clause of
 2026-12-01 and this seat's file of 2026-12-03 (where no count after a process sees the common knock, the count
 is the weight). The builder's two-part product gmul (Def_APFPaper6_TurnRule) is imported. This seat's file of
 13:41 today (the number done twice, over the weight, is the turn of a number against its mirror) is not
 imported.
status: PROVED on their hypotheses. Numbers are pairs of whole numbers on one heading, and they add where ways
 meet. No form of an input is declared, assumed or consumed, and no world of the six is built here. NOT typed:
 that two walks that tie in cost meet; that the count is a multiple of the weight; that a making is such a
 count.
statement: in words. The knock of (u, v) is (-v, u), its mirror is (u, -v), and the knock of its mirror is
 (v, u). The overlap of two numbers is the sum of the products of their like parts. (1) The overlap of a number
 with its mirror is the first part of the number done twice; with the knock of its mirror, the second part;
 with itself, the weight; with its knock, nought. (2) Where the count is a multiple c of the weight, what two
 numbers count together beyond what each counts alone is twice c times their overlap. (3) So for a number and
 its mirror it is twice c times the first part of the number done twice; with the knock of its mirror, the
 second part; with itself, the weight; with its knock, nought; with its reverse, the weight turned over.
 (4) Where c is not nought, two numbers whose counts with their own mirrors and with the knocks of their
 mirrors agree have one number done twice. (5) For two and one the three counts are twice c times three, four
 and five.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TurnRule
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open APFPaper6.TurnRule

namespace APFSib.WhatReadsTheTurn

/-- (1) The overlap of a number with its mirror is the first part of the number done twice; with the knock of
its mirror, the second part; with itself, the weight; with its knock, nought. -/
theorem the_overlap_of_a_number_with_its_mirror_is_the_first_part_of_the_number_done_twice_and_with_the_knock_of_its_mirror_the_second
    (u v : ℤ) :
    u * u + v * (-v) = (gmul (u, v) (u, v)).1 ∧ u * v + v * u = (gmul (u, v) (u, v)).2 ∧
      u * (-v) + v * u = 0 := by
  refine ⟨?_, rfl, by ring⟩
  show u * u + v * (-v) = u * u - v * v
  ring

/-- (2) Where the count is a multiple of the weight, what two numbers count together beyond what each counts
alone is twice that multiple times their overlap. -/
theorem where_the_count_is_a_multiple_of_the_weight_what_two_numbers_count_together_beyond_each_alone_is_twice_the_multiple_times_their_overlap
    (c : ℤ) (W : ℤ × ℤ → ℤ) (hW : ∀ z : ℤ × ℤ, W z = c * (z.1 * z.1 + z.2 * z.2)) (z w : ℤ × ℤ) :
    W (z + w) - W z - W w = 2 * c * (z.1 * w.1 + z.2 * w.2) := by
  rw [hW, hW, hW]
  simp only [Prod.fst_add, Prod.snd_add]
  ring

/-- (3) So what a number and its mirror count together beyond each alone is twice the multiple times the first
part of the number done twice; with the knock of its mirror, the second part; with itself, the weight; with its
knock, nought; and with its plain reverse, the weight turned over, with nothing of the turn in it. -/
theorem what_a_number_counts_with_its_mirror_and_with_the_knock_of_its_mirror_beyond_each_alone_are_the_two_parts_of_the_number_done_twice
    (c : ℤ) (W : ℤ × ℤ → ℤ) (hW : ∀ z : ℤ × ℤ, W z = c * (z.1 * z.1 + z.2 * z.2)) (u v : ℤ) :
    W ((u, v) + (u, -v)) - W (u, v) - W (u, -v) = 2 * c * (gmul (u, v) (u, v)).1 ∧
      W ((u, v) + (v, u)) - W (u, v) - W (v, u) = 2 * c * (gmul (u, v) (u, v)).2 ∧
      W ((u, v) + (u, v)) - W (u, v) - W (u, v) = 2 * c * (u * u + v * v) ∧
      W ((u, v) + (-v, u)) - W (u, v) - W (-v, u) = 0 ∧
      W ((u, v) + (-u, -v)) - W (u, v) - W (-u, -v) = -(2 * c * (u * u + v * v)) := by
  have h := where_the_count_is_a_multiple_of_the_weight_what_two_numbers_count_together_beyond_each_alone_is_twice_the_multiple_times_their_overlap c W hW
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h]
    show 2 * c * (u * u + v * (-v)) = 2 * c * (u * u - v * v)
    ring
  · rw [h]
    rfl
  · rw [h]
  · rw [h]; ring
  · rw [h]; ring

/-- (4) Where the multiple is not nought, two numbers whose counts with their own mirrors agree, and whose
counts with the knocks of their mirrors agree, have one number done twice. -/
theorem where_the_multiple_is_not_nought_the_two_counts_tell_the_number_done_twice
    (c : ℤ) (hc : c ≠ 0) (W : ℤ × ℤ → ℤ) (hW : ∀ z : ℤ × ℤ, W z = c * (z.1 * z.1 + z.2 * z.2))
    (u v u' v' : ℤ)
    (h1 : W ((u, v) + (u, -v)) - W (u, v) - W (u, -v) = W ((u', v') + (u', -v')) - W (u', v') - W (u', -v'))
    (h2 : W ((u, v) + (v, u)) - W (u, v) - W (v, u) = W ((u', v') + (v', u')) - W (u', v') - W (v', u')) :
    gmul (u, v) (u, v) = gmul (u', v') (u', v') := by
  have a := what_a_number_counts_with_its_mirror_and_with_the_knock_of_its_mirror_beyond_each_alone_are_the_two_parts_of_the_number_done_twice c W hW u v
  have b := what_a_number_counts_with_its_mirror_and_with_the_knock_of_its_mirror_beyond_each_alone_are_the_two_parts_of_the_number_done_twice c W hW u' v'
  have hc2 : (2 * c : ℤ) ≠ 0 := mul_ne_zero (by norm_num) hc
  have e1 : 2 * c * (gmul (u, v) (u, v)).1 = 2 * c * (gmul (u', v') (u', v')).1 := by
    rw [← a.1, ← b.1]; exact h1
  have e2 : 2 * c * (gmul (u, v) (u, v)).2 = 2 * c * (gmul (u', v') (u', v')).2 := by
    rw [← a.2.1, ← b.2.1]; exact h2
  exact Prod.ext (mul_left_cancel₀ hc2 e1) (mul_left_cancel₀ hc2 e2)

/-- (5) For two and one: with its mirror, twice the multiple times three; with the knock of its mirror, times
four; with itself, times five. -/
theorem for_two_and_one_the_three_counts_are_twice_the_multiple_times_three_four_and_five
    (c : ℤ) (W : ℤ × ℤ → ℤ) (hW : ∀ z : ℤ × ℤ, W z = c * (z.1 * z.1 + z.2 * z.2)) :
    W ((2, 1) + (2, -1)) - W (2, 1) - W (2, -1) = 2 * c * 3 ∧
      W ((2, 1) + (1, 2)) - W (2, 1) - W (1, 2) = 2 * c * 4 ∧
      W ((2, 1) + (2, 1)) - W (2, 1) - W (2, 1) = 2 * c * 5 := by
  have h := where_the_count_is_a_multiple_of_the_weight_what_two_numbers_count_together_beyond_each_alone_is_twice_the_multiple_times_their_overlap c W hW
  refine ⟨?_, ?_, ?_⟩
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [h]; norm_num

end APFSib.WhatReadsTheTurn
