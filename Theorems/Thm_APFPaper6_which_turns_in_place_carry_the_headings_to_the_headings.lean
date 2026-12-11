/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_which_turns_in_place_carry_the_headings_to_the_headings
title: The turn in place by one plus the unit of the second axis carries the three heading units to heading units, twice over, and gives a one-heading number both headings of the first axis; the turn in place by two plus the unit of the first axis carries the heading unit of the second axis to three along the second axis and four along the third
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 17:50 HST, to this seat's question "Is a turn in place a hold?": "Yes".
 A ruling, recorded in RULING_a_turn_in_place_is_a_hold_2026-11-20. His ruling of 2026-11-16 16:41
 HST, recorded by the other seat: a hold's rearrangement is one-to-one, a permutation of the
 distinctions. Def_APFPaper6_ATurnInPlace (pass 133).
consumes_inputs: none.
statement: a turn in place by u moves a direction v to u times v times the mirror of u.
 (the_turn_by_one_plus_the_second_unit_carries_heading_units_to_heading_units) for u with plain
 part one and second part one: the unit of the first axis goes to minus two along the third, the
 unit of the second to two along the second, the unit of the third to two along the first.
 (the_turn_by_one_plus_the_second_unit_gives_a_one_heading_number_both_headings) that turn in place
 takes the number with plain part a and first part b to the number with parts a, b, a, minus b.
 (the_turn_by_two_plus_the_first_unit_does_not_carry_headings_to_headings) for u with plain part
 two and first part one: the unit of the second axis goes to three along the second axis and four
 along the third.
reading: the first turn is a quarter turn of the grid's own headings, so it rearranges them, and it
 is the kind that gives a one-heading start its second part. The second is a turn by the 3-4-5
 angle and carries a heading to no heading. So read with his ruling of 2026-11-16, the first is a
 hold plainly and the second is one only if the distinctions it rearranges are more than the six
 headings.
not_claimed: which turning numbers the author's yes covers. That the turns of the grid's headings
 are all the holds, or that the 3-4-5 turn is not one. That the rule on file is the ledger's rule.
 A chance. Born.
-/
import Definitions.Def_APFPaper6_ATurnInPlace
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem the_turn_by_one_plus_the_second_unit_carries_heading_units_to_heading_units :
    qmul (qmul ⟨1, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩) (qconj ⟨1, 0, 1, 0⟩) = ⟨0, 0, 0, -2⟩ ∧
      qmul (qmul ⟨1, 0, 1, 0⟩ ⟨0, 0, 1, 0⟩) (qconj ⟨1, 0, 1, 0⟩) = ⟨0, 0, 2, 0⟩ ∧
      qmul (qmul ⟨1, 0, 1, 0⟩ ⟨0, 0, 0, 1⟩) (qconj ⟨1, 0, 1, 0⟩) = ⟨0, 2, 0, 0⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext <;> simp only [qmul, qconj] <;> ring)

theorem the_turn_by_one_plus_the_second_unit_gives_a_one_heading_number_both_headings (a b : ℤ) :
    turnInPlace ⟨1, 0, 1, 0⟩ ⟨a, b, 0, 0⟩ = ⟨a, b, a, -b⟩ := by
  ext <;> simp only [turnInPlace, qmul] <;> ring

theorem the_turn_by_two_plus_the_first_unit_does_not_carry_headings_to_headings :
    qmul (qmul ⟨2, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩) (qconj ⟨2, 1, 0, 0⟩) = ⟨0, 0, 3, 4⟩ := by
  ext <;> simp only [qmul, qconj] <;> ring

end APFPaper6.TurnRule3
