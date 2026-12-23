/-
name: APFSib_ARingBetweenTwoSidesAndAStepOfASide
title: A ring between two sides and a step of a side
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, there is only one (Closet sib/Research/There_is_only_one_2026-12-23), 23 December 2026, 15:03 to 15:07. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Between, OfTheSides. One side steps and the other stays.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheMirrorAsAFamilyOfMarksAndAFamilyTurnedRightOver
import Theorems.Thm_APFSib_If_the_two_at_one_place_are_one_occupant_whose_own_step_moves_both_sides_at_once_the_mirror_stands_still_and_what_is_held_between_them_has_one_turn

set_option autoImplicit false

namespace APFSib.BothWays

open APFSib.ThisIsAdditivity APFSib.PutTogether APFSib.Proposition

/-- a ring between the two sides, by where it stands when they stand so -/
abbrev Between := Stand → Stand → Stand

/-- Records 245 and 248, said of the two SIDES: one side steps, the other stays, and the ring between takes that one step. -/
def OfTheSides (z : Between) : Prop := (∀ x y, z (knock x) y = knock (z x y)) ∧ ∀ x y, z x (knock y) = knock (z x y)

end APFSib.BothWays
