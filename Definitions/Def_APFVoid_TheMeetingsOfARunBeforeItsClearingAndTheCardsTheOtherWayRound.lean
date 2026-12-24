/-
name: APFVoid_TheMeetingsOfARunBeforeItsClearingAndTheCardsTheOtherWayRound
title: The meetings of a run before its clearing and the cards the other way round
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 045, the fourth nought and a single turned pair on 096 (Closet void/fourth-096), 23 December 2026, 17:14. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: ordered, path, back. And the order they end in.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_WhetherReferenceAndSignalReachAsFarAndAnOrderOfEightMeetings
import Definitions.Def_APFVoid_AChoiceOfTheNextMeetingFromTheMarksAsTheyStand
import Theorems.Thm_APFVoid_Four_yes_or_no_answers_that_reference_and_signal_reach_as_far_are_together_that_each_pair_was_met_once_and_an_order_of_eight_with_no_repeat_side_by_side_meets_each_twice
import Theorems.Thm_APFVoid_A_rule_that_looks_only_at_the_marks_as_they_stand_picks_one_whole_run_two_such_rules_differ_at_the_fork_and_end_alike_and_the_calculus_also_lets_one_skip_the_meetings

set_option autoImplicit false

noncomputable section

namespace Astra.Sweep096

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

open ContactRun096 (stepWord moved)

open Crossings096 (face)

open MeetAll096 (stack)

def ordered (t : Line) :=
  (Line096.four t).filter (fun u => !face u) ++ (Line096.four t).filter face

def path : List Try → W
  | [] => .nil _
  | u::p => (stepWord u).append (path p)

def back (x y : Family) := PassBy096.swap (input x y)

end Astra.Sweep096
