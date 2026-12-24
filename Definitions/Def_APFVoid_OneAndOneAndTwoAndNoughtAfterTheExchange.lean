/-
name: APFVoid_OneAndOneAndTwoAndNoughtAfterTheExchange
title: One and one, and two and nought, after the exchange
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 046, one encounter, a vacant visit and the empty history on 096 (Closet void/primitive-096), 23 December 2026, 17:59. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: piece, twiceOne, twoBlank. Two ways of making up the same total.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AChangeThatBringsOneVisitMadeUpWithVacantOnesToTheReadingOfAFilledPairInAHistory
import Definitions.Def_APFVoid_TheExchangeOfOneWithTwoOnSignedNumbersAndOnWordsOfEightVisits
import Theorems.Thm_APFVoid_A_history_of_visits_that_passes_the_three_reversal_noughts_gives_the_fourth_exactly_when_its_filled_pair_alone_reads_as_one_visit_made_up_with_vacant_ones
import Theorems.Thm_APFVoid_At_eight_visits_a_relabelling_that_changes_one_with_two_and_undoes_itself_keeps_every_cancelling_of_two_parts_and_is_not_a_turn_of_the_whole

set_option autoImplicit false

noncomputable section

namespace Astra.Separation046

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

open Exchange046 (alt first)

open Compare046 (afterMerge)

open LevelTrial096 (portsOf edges)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal)

def piece (i : ℕ) := alt (stretch 8 i)

def twiceOne := piece 1 ++ piece 1

def twoBlank := piece 2 ++ piece 0

end Astra.Separation046
