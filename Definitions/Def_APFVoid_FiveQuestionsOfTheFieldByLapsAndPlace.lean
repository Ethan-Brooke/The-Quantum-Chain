/-
name: APFVoid_FiveQuestionsOfTheFieldByLapsAndPlace
title: Five questions of the field by laps and place
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 035, one ring calibrates the two-ring sum (Closet void/one-ring-unit-096), 23 December 2026, 13:17; research, carried under record 196. Definitions are placed apart from theorems, and raised limits are taken out. No statement
 is changed.
status: definitions only.
statement: in words.
 Defined here: laps, place, maker, trip, ask. Free of the port that was used.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheWholeWordOfEachOfTheNinePreparationsAndTheFieldAtTheInlet
import Theorems.Thm_APFVoid_On_096_all_nine_preparations_reach_one_inlet_where_the_whole_field_is_that_of_none_plus_a_measured_part_for_each_bank_and_the_merge_gives_their_total_at_five_units

set_option autoImplicit false

noncomputable section

namespace Astra.UnitTests096

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (zeroJ onlyAtJ JField)

open OccupiedFlight (charge charge_append)

open EmissionMultiplicity (W source)

open TicksBeforePair (site)

open RouteRim096 (firstLap)

open TwoRouteCounts096 (advance block legal)

open Seeker.Dispatch (Room keys)

open UnitReturn096 (fees twice final value)

open UnitSeats096 (Seat index)

open UnitInlet096 (selected)

def laps (j : Fin 5) : Nat := ![1,4,0,4,1] j

def place (j : Fin 5) : V3 := ![⟨1,-1,1⟩,⟨4,-2,4⟩,site,⟨4,2,4⟩,⟨1,1,1⟩] j

def maker (j : Fin 5) : Fr gTwo gTwo := .grid _ (.mk (0,0) true (place j) true)

def trip : Nat → W
  | 0 => .nil _
  | n+1 => (trip n).append (block true)

def ask (j : Fin 5) := (trip (laps j)).append (.single (maker j))

end Astra.UnitTests096
