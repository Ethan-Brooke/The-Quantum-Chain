/-
name: APFSib_TheMirrorOnOneRing
title: The mirror on one ring
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, call 8 and record 193 tested (Closet sib/Research/Held_rings_tested_2026-12-23 and What_a_hold_is_2026-12-23), 23 December 2026, 17:55 and 18:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: mirror. One output turned over.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheWorldOfHeldRingsItsHoldsItsDrawingsAndItsBill
import Theorems.Thm_APFSib_record_193_on_n_held_rings_a_rearrangement_of_the_outputs_respects_the_common_knock_exactly_when_it_is_a_ring_permutation_with_each_ring_knocked_so_it_reaches_record_144s_moves
import Definitions.Def_APFSib_WhatTwoReadingsHaveAlikeAStepThatChangesNoBillAndAStepThatKeepsTheWayRound
import Theorems.Thm_APFSib_A_step_on_the_readings_that_changes_no_bill_of_two_readings_is_a_rearrangement_of_the_outputs_with_each_turned_over_or_not_and_has_a_way_back

set_option autoImplicit false

namespace APFSib.HoldFromTheBill

open APFSib.MobiusOccupant.ContextHoldReach APFSib.RingsFromTheKnock APFSib.HeldRingWorld

variable {n : ℕ}

/-- **5. The mirror changes no bill, and turns the way round to the other.** On one ring, turning one output over changes no bill, and
what it has alike with a knocked one is what it had unlike. So it is no hold. -/
def mirror (o : Outs 1) : Outs 1 := fun p => xor (o p) p.2

end APFSib.HoldFromTheBill
