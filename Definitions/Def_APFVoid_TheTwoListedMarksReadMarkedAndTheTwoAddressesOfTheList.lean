/-
name: APFVoid_TheTwoListedMarksReadMarkedAndTheTwoAddressesOfTheList
title: The two listed marks read marked and the two addresses of the list
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 042, durability, cancellation and how often the members meet on 096 (Closet void/durability-096), 23 December 2026, 15:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: markedHere, listed. And the address set of the list.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ARunClearedAfterTheFirstMeeting
import Definitions.Def_APFVoid_RunsOfTheTwoSingleKnocksAndAValueReadAcrossBothBanks
import Theorems.Thm_APFVoid_A_run_that_makes_only_the_first_of_the_four_meetings_and_is_then_cleared_gives_a_sign_that_changes_at_every_common_turn_and_does_not_cancel_a_member_with_its_reverse
import Theorems.Thm_APFVoid_A_value_read_across_the_two_held_banks_goes_on_one_with_either_single_knock_after_any_run_of_them_and_four_runs_that_bring_it_back_are_still_told_apart_by_paid_questions

set_option autoImplicit false

noncomputable section

namespace Astra.Written096

open APFPaper1.Continuation APFOne LawsOfForm

open APFMark.Inside (Wire twoModulators runWire sideAt)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W source kept)

open HeldPortGate (applyWire acted)

open Once096 (live launch)

open JointReading096 (Family finalRoom)

open NativeGuard096 (data output reads)

def markedHere (s : Room) : Prop := ∀ i : Fin 2, value (s.2.1 i)=true

def listed : Finset (Rec gTwo) := Finset.univ.map (inrE gTwo)

end Astra.Written096
