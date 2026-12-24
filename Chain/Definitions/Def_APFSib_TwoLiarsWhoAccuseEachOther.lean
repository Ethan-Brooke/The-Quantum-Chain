/-
name: APFSib_TwoLiarsWhoAccuseEachOther
title: Two liars who accuse each other
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, where the liars are in the joint of two, Closet 1e41fa620, 22 December 2026, on the author's word to him of 22:02, "Where are the liars in this"; research, carried under record
 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 up, down: a number on the first heading alone, and on the second alone. accusing: the one up and the other down, with the one down and the other up.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheSixteenStepsOfTwoAndAStepThatDoesNotSayWhichIsWhich
import Theorems.Thm_APFSib_a_step_of_two_that_does_not_say_which_is_which_and_along_which_what_they_hold_is_held_is_one_step_of_each_and_then_a_turn_of_either_is_the_same

set_option autoImplicit false

namespace APFSib.WhereTheLiarsAre

open APFOccupant.RankFour APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants APFSib.WhatStandsStill APFSib.TheTwosOwnStep

def up : Num4 := ⟨1, 0, 0, 0⟩

def down : Num4 := ⟨0, 0, 1, 0⟩

/-- two liars who accuse each other: the one up and the other down, with the one down and the other up -/
def accusing : Raw4 := add4 (raw4 up down) (raw4 down up)

end APFSib.WhereTheLiarsAre
