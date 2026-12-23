/-
name: APFVoid_ThePortAndItsTwoHeadingsAfterEachNumberOfLaps
title: The port and its two headings after each number of laps
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 036, two local sign controls on one 096 flight (Closet void/member-local-units-096), 23 December 2026, 13:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: laps, carrier, coeff, startCell, sample, res, sig, imag, gate, ask. And the question of one reference flight.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_GuardsThatAskOneBankAndTheLapsThatTheyAdd
import Theorems.Thm_APFVoid_On_096_each_bank_by_a_guard_of_its_own_adds_none_or_two_or_four_laps_to_one_flight_and_two_opposite_settings_have_every_paid_future_of_two_empty_ones
import Theorems.Thm_APFVoid_The_rule_of_the_flight_at_the_fixed_port_after_two_and_four_and_six_and_eight_and_ten_laps_worked_out_one_cell_at_a_time

set_option autoImplicit false

noncomputable section

namespace Astra.LocalReceiver096

open APFPaper6 APFPaper6.TurnRule3 APFPaper1.Continuation APFOne

open TwoWaysGrid (JField zeroJ onlyAtJ gainPair)

open TwoWays (Joint2)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W kept source state)

open UnitSeats096 (Seat val index)

open LocalFlights096 (chosen level)

open LocalKernel096 (atPort applyRows firstRows)

open TicksBeforePair (site)

def laps (k : Fin 5) := 2+2*k.val

def carrier (k : Fin 5) := state (laps k)

def coeff (k : Fin 5) : Joint2 :=
  ![(⟨0,1,1,0⟩,⟨-1,0,0,1⟩),(⟨8,0,0,-4⟩,⟨0,4,8,0⟩),
    (⟨0,6,2,0⟩,⟨-2,0,0,6⟩),(⟨48,0,0,-12⟩,⟨0,12,48,0⟩),(⟨0,120,24,0⟩,⟨-24,0,0,120⟩)] k

def startCell : Joint2 := (⟨0,0,0,-4⟩,⟨0,4,0,0⟩)

def sample (k : Fin 5) := applyRows (coeff k) startCell

def res (j : Joint2) : GaussianInt := ⟨j.1.r,j.1.x⟩

def sig (j : Joint2) : GaussianInt := ⟨j.2.r,j.2.x⟩

def imag (n : ℤ) : GaussianInt := ⟨0,n⟩

def gate : Fr gTwo gTwo := .grid _ (.mkPair (0,0) atPort true)

def ask (j : Fin 5) : W := (UnitTests096.trip (laps j)).append (.single gate)

end Astra.LocalReceiver096
