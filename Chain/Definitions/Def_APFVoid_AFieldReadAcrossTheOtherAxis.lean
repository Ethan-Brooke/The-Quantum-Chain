/-
name: APFVoid_AFieldReadAcrossTheOtherAxis
title: A field read across the other axis
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 043 and 044, repetition from one load and which meetings the cancellations can count on 096 (Closet void/reach-096 and void/open-096), 23 December 2026, 16:27 and 16:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: flip. Its two places changed over.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheFourTrialsOfOneRoundAnyNumberOfRoundsAndWhereTheyLead
import Theorems.Thm_APFVoid_From_one_load_the_same_four_guarded_trials_can_be_made_again_any_finite_number_of_times_each_pair_met_once_a_round_and_the_whole_history_still_pays_for_three_records

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3

open APFPaper6.MarkGrid (tickField onlyAt behind ahead)

open APFPaper6.MarkWorld (relay)

open APFPaper6.TwoWays (Joint2 cmul)

open APFPaper6.TwoWaysGrid (JField tickFirst tickSecond swapJ zeroJ gainPair onlyAtJ)

open APFOne APFOne.TurnWriter APFOne.OccupiedFlight

open APFOne.CornerScalar (state joint field num)

open APFOne.LoadedInlet (fly)

open APFOne.TicksBeforePair (site)

open Seeker.FlightSymbol (Slice gain advance impulse exchange)

open Seeker.Dispatch (keys Room)

open Seeker.Derivation (sameWord flatFinish)

open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101 roomAdd101)

open Seeker.Return (satisfies)

open Seeker.Order102 (previous102)

open Seeker.Price086 (bill86)

open Seeker.Reuse116

noncomputable section

namespace Astra.ReferenceReach096

open Seeker.Before117

open Astra.RouteRim096 (firstLap secondLap)

def flip (F : JField) : JField := fun p q => swapJ (F q p)

end Astra.ReferenceReach096
