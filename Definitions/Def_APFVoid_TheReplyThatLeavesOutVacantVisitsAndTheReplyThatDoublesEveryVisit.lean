/-
name: APFVoid_TheReplyThatLeavesOutVacantVisitsAndTheReplyThatDoublesEveryVisit
title: The reply that leaves out vacant visits and the reply that doubles every visit
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 046, one encounter, a vacant visit and the empty history on 096 (Closet void/primitive-096), 23 December 2026, 17:59. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: swallow, double. The two controls.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_OneFixedReplyForEachKindOfVisitAndTheWordItMakes
import Definitions.Def_APFVoid_OneAndOneAndTwoAndNoughtAfterTheExchange
import Theorems.Thm_APFVoid_With_one_fixed_reply_to_each_kind_of_visit_the_one_visit_is_carried_to_a_history_and_a_vacant_visit_kept_apart_from_none_exactly_when_the_fourth_nought_holds
import Theorems.Thm_APFVoid_After_the_exchange_of_one_with_two_the_two_ways_of_making_up_the_same_total_stand_apart_and_one_question_of_the_signal_at_seventy_four_tells_them_at_four_records

set_option autoImplicit false

noncomputable section

namespace Astra.Vacancy046

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open Line096 (Line Try Pass stop obs arm pair enabled permits)

open LineWire096 (tab finish)

open JointFlight096 (Slot)

open JointReading096 (grid)

open Written096 (markedHere)

open Selected096 (Cut)

open Complete096 (input)

open SameStop096 (Ends)

open Lone096 (Tap Tape cell done val)

open Lone096.Tap

open Balance046 (same exactSame together stretch value rev opposite)

open ReturnPass096 (blank)

open Local046 (Rule act)

open Isolated046 (supplies)

open LevelTrial096 (portsOf edges)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal)

def swallow : Rule
  | up => stretch 8 2
  | down => rev (stretch 8 2)
  | rest => []

def double : Rule := fun i => [i,i]

end Astra.Vacancy046
