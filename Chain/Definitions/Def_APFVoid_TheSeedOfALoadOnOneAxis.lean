/-
name: APFVoid_TheSeedOfALoadOnOneAxis
title: The seed of a load on one axis
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 043 and 044, repetition from one load and which meetings the cancellations can count on 096 (Closet void/reach-096 and void/open-096), 23 December 2026, 16:27 and 16:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: seed, start. And the start it has.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AFieldReadAcrossTheOtherAxis
import Theorems.Thm_APFVoid_Two_rooms_with_the_same_book_and_marks_whose_fields_match_read_across_the_other_axis_let_exactly_the_same_words_run_for_words_on_the_three_spent_records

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

open Seeker.FlightSymbol (Slice gain impulse exchange)

open Seeker.Dispatch (keys Room)

open Seeker.Derivation (sameWord flatFinish)

open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101 roomAdd101)

open Seeker.Return (satisfies)

open Seeker.Order102 (previous102)

open Seeker.Price086 (bill86)

open Seeker.Reuse116

noncomputable section

namespace Astra.LapTests096

open Seeker.Before117

open Astra.RouteRim096 (firstLap secondLap)

open Astra.ReferenceReach096

open Astra.EmissionMultiplicity (kept)

open Astra.TwoRouteCounts096 (room)

open Astra.RailReference096 (reference signal)

open Astra.JointReading096 (finalRoom)

open Astra.JointFlight096 (Slot code)

def seed (j : Joint2) := onlyAtJ site site (gainPair false j)

def start := joint Seeker.Derivation.zeroGain TwoWays.singlet

open Seeker.Lineage091 (move91)

open TwoRouteCounts096 (advance)

end Astra.LapTests096
