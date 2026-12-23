/-
name: APFBuilder_WhatAKnockOfTheFirstDoesIsFixedByWhatTheyHoldAndTwoByThemselves
title: What a knock of the first does is fixed by what they hold, and two by themselves
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 22 December 2026, on Sib's page of 20:57 on P10's second sentence; research, under record 196.
status: definitions only.
statement: in words.
 FixedByWhatTheyHold: joints that are held alike are held alike when the first has taken a knock. Alone: one object, where a knock of all the rings at once is no change (row 4029).
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatTwoHoldInRingsOnceKnockedStillASumOfPairsAndChangesThatGoWithTheKnock
import Theorems.Thm_APFSib_if_the_rings_of_two_knocked_once_still_hold_a_sum_of_pairs_and_changing_over_and_both_knocking_reach_what_they_hold_as_holds_a_turn_of_either_is_the_same

set_option autoImplicit false

namespace APFBuilder.TwoAndB01

open APFSib.WaysToHoldTogether APFSib.NothingMoreThanPairs

variable {W : Type*} [AddCommGroup W] {knock : W →+ W} {J : Joint →+ W}

/-- What a knock of the first does to what they hold is fixed by what they hold. Which change it is, is not said, nor that it is a hold. -/
def FixedByWhatTheyHold (J : Joint →+ W) : Prop := ∀ A B, J A = J B → J (turnFirst A) = J (turnFirst B)

/-- One object, where a knock of every ring at once is no change (row 4029). -/
def Alone (w w' : (ℤ × ℤ) × (ℤ × ℤ)) : Prop := ∃ m : ℕ, w' = rings^[m] w

end APFBuilder.TwoAndB01
