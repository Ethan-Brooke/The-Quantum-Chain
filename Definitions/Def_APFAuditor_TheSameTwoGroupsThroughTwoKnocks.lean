/-
name: APFAuditor_TheSameTwoGroupsThroughTwoKnocks
title: The same two groups through two knocks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (267), Closet branch auditor/267-09ddd3ec, 21 December 2026; research, carried
 under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. splitAt: three totals from one moving part and one staying part. gate: the control, a rule that does not add.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_WhatTwoHoldTakesOneStepOrNoneInEachOnesOwnStep
import Theorems.Thm_APFSib_if_what_two_hold_takes_one_step_or_none_in_each_ones_own_step_and_adds_in_each_number_then_a_turn_of_either_is_a_turn_of_it_the_same_way_round

set_option autoImplicit false

namespace Auditor267

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing

open APFSib.OneStepOrNone

def splitAt (z z' z'' : G) : Prop :=
  ∃ m r : G, z = m + r ∧ z' = quarter * m + r ∧ z'' = quarter * (quarter * m) + r

/-- Spanning and both one-step alternatives alone do not imply oddness.
    This example is deliberately not additive in the first input. -/
def gate (x y : G) := if x = 0 then 0 else y

end Auditor267
