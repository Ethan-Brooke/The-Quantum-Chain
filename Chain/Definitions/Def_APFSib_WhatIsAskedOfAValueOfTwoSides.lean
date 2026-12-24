/-
name: APFSib_WhatIsAskedOfAValueOfTwoSides
title: What is asked of a value of two sides
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, both turn it (Closet sib/Research/Both_turn_it_2026-12-23), 23 December 2026, 15:58 and 16:01. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Shared. To a next stand with either, over with the second reversed, and changed at every common knock.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheMarksOnTheRingsBetweenTwoSides
import Definitions.Def_APFAuditor_AStepToOneOfTheTwoNextStands
import Definitions.Def_APFSib_TheMirrorAsAFamilyOfMarksAndAFamilyTurnedRightOver
import Theorems.Thm_APFSib_If_each_ring_between_two_sides_takes_the_step_of_either_wherever_it_starts_and_neither_family_is_recorded_both_sentences_of_P10_follow_of_whatever_is_read_of_those_rings
import Theorems.Thm_APFAuditor_If_each_step_of_a_side_takes_a_ring_to_one_of_its_two_next_stands_the_right_side_reversed_reverses_it_and_a_step_of_both_changes_it_then_all_steps_go_one_way_round
import Theorems.Thm_APFSib_If_the_two_at_one_place_are_one_occupant_whose_own_step_moves_both_sides_at_once_the_mirror_stands_still_and_what_is_held_between_them_has_one_turn

set_option autoImplicit false

namespace APFSib.BothTurnIt

open APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether APFSib.TheCalculussRing APFSib.BothWays APFSib.OnlyOne

open APFBuilder.TheCommonKnock651 APFAuditor.Overlap303 APFSib.InOnePlace

/-- What is asked of a value of the two sides (Auditor 303): a step of either side takes it to a next stand; the second turned right over turns it
right over; and it changes at every common knock. -/
structure Shared (z : Between) : Prop where
  first : ∀ x y, Adjacent (z x y) (z (knock x) y)
  second : ∀ x y, Adjacent (z x y) (z x (knock y))
  over : ∀ x y, z x (reverse y) = reverse (z x y)
  held : ∀ x y, z (knock x) (knock y) ≠ z x y

end APFSib.BothTurnIt
