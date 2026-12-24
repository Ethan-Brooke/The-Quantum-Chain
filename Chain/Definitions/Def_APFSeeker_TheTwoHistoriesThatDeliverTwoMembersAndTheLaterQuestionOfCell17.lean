/-
name: APFSeeker_TheTwoHistoriesThatDeliverTwoMembersAndTheLaterQuestionOfCell17
title: The two histories that deliver two members and the later question of cell 17
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: arrive, answer, inspect. At three records in all.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_WhatCanFollowAWordOfTheOriginalServiceAtABudget
import Definitions.Def_APFSeeker_TheWireThatKeepsOneThingMore
import Definitions.Def_APFSeeker_TwoMembersChangedOverAtSomePlacesAndNotAtOthers
import Theorems.Thm_APFSeeker_On_the_original_service_a_finished_wire_that_leaves_the_listed_marks_on_keeps_the_whole_task_and_what_can_follow_is_then_told_by_the_listed_and_the_inner_marks_alone
import Theorems.Thm_APFSeeker_A_second_fixed_wire_of_the_same_form_keeps_the_total_and_one_thing_more_whether_some_member_carried_both_first_marks
import Theorems.Thm_APFSeeker_A_reading_of_two_members_goes_only_by_their_total_exactly_when_it_is_left_as_it_was_by_changing_the_two_over_at_any_places_one_likes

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

def arrive (p : Data) := Seeker.Coupling.trial.append (applyWire (load p))

def answer (d : Bool) (p : Data) := (arrive p).append (applyWire (wire d))

variable (B : NNReal) (hc : 1 ≤ B) (hr : Respects B)

def inspect := Seeker.Cells151.readCell (.inr 17)

end Seeker.Delivery376
