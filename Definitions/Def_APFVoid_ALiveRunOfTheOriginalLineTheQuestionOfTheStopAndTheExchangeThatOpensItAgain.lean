/-
name: APFVoid_ALiveRunOfTheOriginalLineTheQuestionOfTheStopAndTheExchangeThatOpensItAgain
title: A live run of the original line, the question of the stop, and the exchange that opens it again
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 045, the fourth nought and a single turned pair on 096 (Closet void/fourth-096), 23 December 2026, 17:14. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Live, hr, askStop, sampled, flipWord, flipped. With what each leaves.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheMeetingsOfARunBeforeItsClearingAndTheCardsTheOtherWayRound
import Theorems.Thm_APFVoid_The_original_directed_run_of_meetings_can_be_said_without_its_clearing_and_when_its_stop_test_passes_each_pair_has_been_met_once_and_the_cards_lie_the_other_way_round

set_option autoImplicit false

noncomputable section

namespace Astra.Reopen096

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

open Sweep096 (back path)

open NativeGuard096 (ask output data)

open LineWire096 (halt)

open PassBy096 (move)

def Live (w : W) (s : Room) (t : Line) (l : List Slot) :=
  Executes step w source s ∧ charge w=keys ∧ Cut s t l

abbrev hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow 1 (by norm_num)

def askStop : W := ask halt id

def sampled (s : Room) := output halt id s

def flipWord : W := Shield096.run move

def flipped (s : Room) := Shield096.out move s

end Astra.Reopen096
