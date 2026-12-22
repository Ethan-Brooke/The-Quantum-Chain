/-
name: APFBuilder_WhatTwoHoldAsAPartThatTakesTheStepAndAPartThatStays
title: What two hold as a part that takes the step and a part that stays
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/602, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. Split: the two parts, their sum, the step of the one, and the staying of the other.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_WhatTwoHoldTakesOneStepOrNoneInEachOnesOwnStep
import Theorems.Thm_APFSib_if_what_two_hold_takes_one_step_or_none_in_each_ones_own_step_and_adds_in_each_number_then_a_turn_of_either_is_a_turn_of_it_the_same_way_round

set_option autoImplicit false

namespace Builder.PartlyOwn602

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing APFSib.OwnStep

open APFSib.OneStepOrNone

/-- What two hold, as the one's number goes: a part that takes its step and a part that stays. -/
structure Split (f : G → G) where
  own : G → G
  rest : G → G
  sum : ∀ x, f x = own x + rest x
  steps : ∀ x, own (quarter * x) = quarter * own x
  stays : ∀ x, rest (quarter * x) = rest x

end Builder.PartlyOwn602
