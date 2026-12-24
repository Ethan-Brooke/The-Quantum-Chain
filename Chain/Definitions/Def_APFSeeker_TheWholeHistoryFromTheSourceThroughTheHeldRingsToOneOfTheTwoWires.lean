/-
name: APFSeeker_TheWholeHistoryFromTheSourceThroughTheHeldRingsToOneOfTheTwoWires
title: The whole history from the source through the held rings to one of the two wires
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: flight. For two members.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheTwoHistoriesThatDeliverTwoMembersAndTheLaterQuestionOfCell17
import Definitions.Def_APFSeeker_TheWordThatPicksTheFirstMarksUpFromTheTwoHeldRings
import Theorems.Thm_APFSeeker_After_the_counting_wire_what_can_follow_is_told_by_the_total_of_the_two_members_and_after_the_other_wire_by_the_total_and_whether_both_first_marks_came_on_one_member
import Theorems.Thm_APFSeeker_A_fixed_pick_up_takes_the_first_marks_of_two_members_from_the_two_held_rings_and_sets_the_second_and_leaves_the_room_as_if_the_two_had_been_loaded

set_option autoImplicit false

noncomputable section

namespace Seeker.Delivery376

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open OccupiedFlight (charge charge_append)

open TicksBeforePair (site)

open Astra

open EmissionMultiplicity (W source kept)

open Seeker.Dispatch (Room keys)

open APFMark.Inside (Wire twoModulators)

open HeldPortGate (applyWire acted resetWire initial)

open LawsOfForm

open Seeker.Raw376

open Seeker.Trial150 (Complete)

def flight (d : Bool) (p : Data) := (inbound p).append (applyWire (wire d))

variable (B : NNReal) (hc : 1 ≤ B) (hr : Respects B)

end Seeker.Delivery376
