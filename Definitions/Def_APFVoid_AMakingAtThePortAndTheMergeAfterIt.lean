/-
name: APFVoid_AMakingAtThePortAndTheMergeAfterIt
title: A making at the port and the merge after it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 036, two local sign controls on one 096 flight (Closet void/member-local-units-096), 23 December 2026, 13:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: pick, deposit, handoff, endRoom, column, out, onRowOnly. The same word for every total.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ThePortAndItsTwoHeadingsAfterEachNumberOfLaps
import Theorems.Thm_APFVoid_At_one_fixed_port_the_second_heading_against_the_first_gives_the_sum_of_the_two_settings_and_at_four_units_in_all_five_questions_tell_the_five_totals_apart

set_option autoImplicit false

noncomputable section

namespace Astra.LocalDeliver096

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open TwoWaysGrid (JField onlyAtJ zeroJ madeSecondF)

open TwoWays (Joint2 gainSecond)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Lineage091 (move91)

open TicksBeforePair (site)

open LocalKernel096 (atPort)

open UnitSeats096 (Seat val index)

open EmissionMultiplicity (W source kept)

open LocalFlights096 (chosen level)

open LocalReceiver096 (laps carrier coeff sample res sig imag)

open FourPortMerge (merge takeCol)

def pick : Fr gTwo gTwo := .grid _ (.mk (0,0) false atPort true)

def deposit (k : Fin 5) := act pick (carrier k)

def handoff := (Word.single pick).append merge

def endRoom (k : Fin 5) := act takeCol (move91^[4] (deposit k))

def column (k : Fin 5) := gainSecond true (sample k)

def out (k : Fin 5) := CornerScalar.joint (8,0) (column k)

def onRowOnly (F : JField) := ∀ p,p≠site → ∀ q,F p q=zeroJ

end Astra.LocalDeliver096
