/-
name: APFAuditor_AStepToOneOfTheTwoNextStands
title: A step to one of the two next stands
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 303, private checks notified for research intake by Auditor 304 (Closet auditor/303), 23 December 2026, 15:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Adjacent. One forward or one back.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheRingsOfAPlaceAHoldOfAContextAndATurnAsTheKnockOfEveryRingOfIt
import Definitions.Def_APFSib_ARingBetweenTwoSidesAndAStepOfASide
import Theorems.Thm_APFBuilder_If_what_stands_between_two_occupants_is_rings_that_tell_of_both_each_is_a_ring_that_both_own_and_it_takes_the_one_turn_of_either_the_same_way_round
import Theorems.Thm_APFSib_A_step_of_a_side_is_one_step_of_the_ring_between_and_the_own_step_of_the_one_turns_it_right_over_and_held_along_that_step_both_sides_go_the_same_way_round

set_option autoImplicit false

namespace APFAuditor.Overlap303

open APFBuilder.TheCommonKnock651 APFSib.ThisIsAdditivity APFSib.Proposition
  APFSib.PutTogether APFSib.TheCalculussRing

/-- Consecutive steps can choose their signs separately. -/
def Adjacent (s t : Stand) : Prop := t = knock s ∨ t = knock (reverse s)

end APFAuditor.Overlap303
