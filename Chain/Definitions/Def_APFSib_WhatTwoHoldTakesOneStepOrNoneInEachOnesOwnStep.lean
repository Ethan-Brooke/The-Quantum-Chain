/-
name: APFSib_WhatTwoHoldTakesOneStepOrNoneInEachOnesOwnStep
title: What two hold takes one step or none, in each one's own step
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, 21 December 2026, 20:36 Pacific (MSG Sib 654); research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. one_step_or_none_first, one_step_or_none_second: in the one's step what they hold takes one step or none.
 2. product: the product, as a rule that adds in each number.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTwoSidesOfADrawingOnAStrip
import Theorems.Thm_APFSib_one_step_of_the_first_takes_its_own_two_marks_and_what_the_second_has_left_on_its_strip_by_the_same_round_while_the_second_stays

set_option autoImplicit false

namespace APFSib.OneStepOrNone

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing APFSib.OwnStep

/-- (S) for the first: in its one step what they hold takes one step, or none. It may differ from state to state. -/
def one_step_or_none_first (B : G →+ G →+ G) : Prop := ∀ x y, B (quarter * x) y = B x y ∨ B (quarter * x) y = quarter * B x y

/-- (S) for the second. -/
def one_step_or_none_second (B : G →+ G →+ G) : Prop := ∀ x y, B x (quarter * y) = B x y ∨ B x (quarter * y) = quarter * B x y

/-- The same-way rule meets both conditions. -/
def product : G →+ G →+ G := AddMonoidHom.mul

end APFSib.OneStepOrNone
