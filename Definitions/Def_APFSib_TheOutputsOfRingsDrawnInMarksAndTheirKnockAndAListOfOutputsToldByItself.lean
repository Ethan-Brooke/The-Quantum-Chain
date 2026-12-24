/-
name: APFSib_TheOutputsOfRingsDrawnInMarksAndTheirKnockAndAListOfOutputsToldByItself
title: The outputs of rings drawn in marks and their knock and a list of outputs told by itself
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the case tied together (Closet sib/Research/The_case_tied_together_2026-12-23), 23 December 2026, 18:35. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: outs, knocked, ToldByItself. Over every raw configuration of the family.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFBuilder_a_held_ring_drawn_in_marks_has_marks_3_and_7_as_its_outputs_the_original_knock_keeps_it_held_and_turns_them_a_quarter_and_every_two_outputs_are_met
import Definitions.Def_APFSib_ARearrangementOfAListOfOutputsAHoldThatGoesWithAKnockAndWhatNoHoldChanges
import Theorems.Thm_APFSib_If_no_reading_but_a_plain_number_stands_still_through_every_hold_of_a_list_of_outputs_then_its_common_knock_does_nothing_or_turns_all_over_or_is_the_knock_of_held_rings

set_option autoImplicit false

namespace APFSib.RawStep

open APFBuilder.OccupantRebuilt APFSib.MobiusOccupant.ContextHoldReach APFSib.RingsFromTheKnock

variable {N : ℕ}

/-- What `N` rings drawn in marks give at their outputs. -/
def outs (z : Fin N → MarkRing) : Outs N := fun p => outR (z p.1) p.2

/-- All of them knocked together, by the original knock. -/
def knocked (z : Fin N → MarkRing) : Fin N → MarkRing := fun r => knockR (z r)

/-- What a context lists is **told by itself** when what it reads after a knock follows from what it reads before. -/
def ToldByItself (L : Set (Fin N × Bool)) : Prop :=
  ∀ z z' : Fin N → MarkRing, (∀ p ∈ L, outs z p = outs z' p) → ∀ p ∈ L, outs (knocked z) p = outs (knocked z') p

end APFSib.RawStep
