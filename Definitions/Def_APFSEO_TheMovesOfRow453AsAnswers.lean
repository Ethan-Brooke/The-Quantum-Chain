/-
name: APFSEO_TheMovesOfRow453AsAnswers
title: The moves of row 453 as answers
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What the common turn already guarantees" (Closet apf-seo/time-response-sources-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: moves. Any open gates.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ARuleThatChoosesWhenToCrossWhileTheGatesAnswerFreely
import Definitions.Def_APFSEO_TheNineStatesThatCanFollowAnEarlyCrossingAndHowManyChangesAreLeft
import Definitions.Def_APFSEO_WhatTheTestsOfTheEndsAskOfAStep
import Theorems.Thm_APFSEO_A_rule_chooses_when_to_cross_the_drive_while_any_open_gate_may_answer_and_where_the_gates_can_answer_so_that_no_crossing_helps_the_rule_must_not_cross
import Theorems.Thm_APFSEO_Crossed_back_after_three_of_its_four_changes_a_ring_has_two_orders_open_and_yet_one_end_since_every_run_of_changes_from_there_stops_at_one_settled_state_in_at_most_five
import Theorems.Thm_APFSEO_Five_steps_of_the_self_timed_ring_are_the_turn_of_the_calculus_yet_the_way_back_passes_the_same_tests_of_its_ends_and_shows_the_same_input_at_each_return

set_option autoImplicit false

namespace GateSource

open LawsOfForm OwnMotion CompletionStudy

open APFPaper5.K1.SideAndRing (St held knock)

open FreeGate (Back)

open APFSib.E4AsWritten (TurnsSome)

/-- The choices are exactly the updates in Sib's original any-order relation. -/
def moves (z : St) (g : Gates) : Prop := TurnsSome z.1 z.2 g

end GateSource
