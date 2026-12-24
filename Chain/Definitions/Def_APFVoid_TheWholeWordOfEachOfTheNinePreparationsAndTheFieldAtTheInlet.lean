/-
name: APFVoid_TheWholeWordOfEachOfTheNinePreparationsAndTheFieldAtTheInlet
title: The whole word of each of the nine preparations and the field at the inlet
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 035, one ring calibrates the two-ring sum (Closet void/one-ring-unit-096), 23 December 2026, 13:17; research, carried under record 196. Definitions are placed apart from theorems, and raised limits are taken out. No statement
 is changed.
status: definitions only.
statement: in words.
 Defined here: arrive, trial, selected, field, readPort. Entry, flight and merge.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_FivePortsWithTheirLapsOutAndBack
import Definitions.Def_APFVoid_NinePreparationsOfTwoBanksAndFiveOffersThatAskOfBoth
import Theorems.Thm_APFVoid_On_096_one_packet_by_one_of_five_ports_comes_home_as_sixteen_times_a_total_from_minus_two_to_two_beside_one_reference_and_through_the_original_merge_as_sixty_four_times_it
import Theorems.Thm_APFVoid_On_096_each_of_two_banks_can_be_absent_or_minus_or_plus_and_of_five_fixed_offers_exactly_the_one_that_fits_their_total_runs_with_no_record_of_either

set_option autoImplicit false

noncomputable section

namespace Astra.UnitInlet096

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open OccupiedFlight (charge charge_append)

open TicksBeforePair (site)

open TwoWaysGrid (JField onlyAtJ)

open WriterBoundary (addField)

open EmissionMultiplicity (W kept source)

open Seeker.Dispatch (Room keys)

open UnitSeats096 (Seat index val entry)

open UnitReturn096 (port fees inlet final circuit returned twice)

open FourPortMerge (merge)

def arrive (a b : Seat) (k : Fin 5) := (entry a b k).append (circuit k)

def trial (a b : Seat) (k : Fin 5) := (arrive a b k).append merge

def selected (a b : Seat) := trial a b (index a b)

def field (a b : Seat) := (returned (index a b)).1.2

def readPort (k : Fin 5) : W := .single (.grid _ (.rd (0,0) false (port k) true))

end Astra.UnitInlet096
