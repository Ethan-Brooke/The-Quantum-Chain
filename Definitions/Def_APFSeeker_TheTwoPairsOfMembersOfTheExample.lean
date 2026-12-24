/-
name: APFSeeker_TheTwoPairsOfMembersOfTheExample
title: The two pairs of members of the example
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: examplePair. One mark changed over.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TwoMembersChangedOverAtOnePlace
import Definitions.Def_APFSeeker_TheWholeHistoryFromTheSourceThroughTheHeldRingsToOneOfTheTwoWires
import Theorems.Thm_APFSeeker_A_reading_of_two_members_goes_only_by_their_total_exactly_when_it_is_left_as_it_was_by_changing_the_two_over_at_any_single_place
import Theorems.Thm_APFSeeker_From_two_held_rings_the_counting_wire_leaves_in_all_that_can_follow_just_the_total_of_the_two_members_and_the_other_wire_one_thing_more_at_the_same_three_records
import Theorems.Thm_APFSeeker_The_two_families_of_the_example_give_the_same_number_the_same_certified_readings_and_paid_futures_on_the_original_service_and_different_loaded_rooms_on_the_rebuilt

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

open Seeker.Raw376 Seeker.Raw375

def examplePair (c a : Bool) : Data := (row c a, row c (!a))

variable (B : NNReal) (hc : 1 ≤ B) (hr : Respects B)

end Seeker.Delivery376
