/-
name: APFSib_AKnockThatDoesNothingOrTurnsEveryOutputOver
title: A knock that does nothing or turns every output over
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, call 8 tested (Closet sib/Research/Held_rings_tested_2026-12-23), 23 December 2026, 17:45. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Bare. For any list of outputs.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ARearrangementOfAListOfOutputsAHoldThatGoesWithAKnockAndWhatNoHoldChanges
import Theorems.Thm_APFSib_If_no_reading_but_a_plain_number_stands_still_through_every_hold_of_a_list_of_outputs_then_its_common_knock_does_nothing_or_turns_all_over_or_is_the_knock_of_held_rings

set_option autoImplicit false

namespace APFSib.RingsFromTheKnock

open APFSib.MobiusOccupant.ContextHoldReach

variable {S : Type*}

/-- The holds that turn one output over, and that change two outputs over, go with a knock that is bare. -/
def Bare (π : Equiv.Perm S) (s : S → Bool) : Prop := (∀ o, turn π s o = o) ∨ ∀ o p, turn π s o p = !(o p)

end APFSib.RingsFromTheKnock
