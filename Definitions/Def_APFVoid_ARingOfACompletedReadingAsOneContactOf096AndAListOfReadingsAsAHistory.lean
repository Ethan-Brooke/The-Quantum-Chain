/-
name: APFVoid_ARingOfACompletedReadingAsOneContactOf096AndAListOfReadingsAsAHistory
title: A ring of a completed reading as one contact of 096 and a list of readings as a history
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 050, which distinctions survive the held family comparison on 096 (Closet void/held-096), 23 December 2026, 19:31. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: tap, signs, row, line. Two marked outputs are the forward contact, two unmarked the backward, and a split a vacant visit.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoHistoriesThatAgreeOnceVacantVisitsHaveLinedTheirReferencesUp
import Definitions.Def_APFBuilder_AQuestionThatMayBeAskedAndWhatCanFollowAFamilyOfReadingsAndThePlaceARunOfHopsReachesOnSuchQuestions
import Theorems.Thm_APFVoid_One_common_word_on_the_three_paid_keys_hides_every_difference_of_the_finished_histories_or_none_and_with_the_references_lined_up_the_signed_readings_are_the_whole_numbers
import Theorems.Thm_APFBuilder_On_the_questions_that_may_be_asked_families_of_one_number_are_one_object_the_places_runs_of_hops_reach_on_held_rings_are_the_grid_and_none_is_paid_less_than_nought

set_option autoImplicit false

noncomputable section

namespace Astra.Pair050

open APFPaper1.Continuation APFOne

open APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K2Readout APFSib.K1OnNRings APFSib.K1FromTheTable

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open APFBuilder.Derived661 APFBuilder.Derived662

open Lone096 (Tap Tape cell done play val)

open Lone096.Tap

open Divide047 (point atEnd equal)

open Balance046 (together)

open Reading048 (sync signed cancellation)

open ReturnPass096 (blank)

open EmissionMultiplicity (source W)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open JointReading096 (finalRoom)

open LiveRounds096 (three four)

variable {n : ℕ}

/-- One pair of Boolean outputs, one existing 096 contact. -/
def tap (x y : Bool) : Tap := if x then (if y then up else rest) else (if y then rest else down)

def signs (o : Outs n) (r : Fin n) := tap (o (r,false)) (o (r,true))

def row (o : Outs n) : Tape := List.ofFn (signs o)

def line (P : List (Outs n)) : Tape := P.flatMap row

end Astra.Pair050
