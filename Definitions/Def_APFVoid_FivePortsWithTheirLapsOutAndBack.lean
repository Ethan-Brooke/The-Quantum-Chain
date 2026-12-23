/-
name: APFVoid_FivePortsWithTheirLapsOutAndBack
title: Five ports with their laps out and back
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 035, one ring calibrates the two-ring sum (Closet void/one-ring-unit-096), 23 December 2026, 13:17; research, carried under record 196. Definitions are placed apart from theorems, and raised limits are taken out. No statement
 is changed.
status: definitions only.
statement: in words.
 Defined here: value, oddArm, outLaps, backLaps, port, pick, leg, circuit, taken, returned, twice, inlet, packet, final, row, fees. Six laps in all, four and two or two and four.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheInletOf096ForEachPairOfHeldSigns
import Theorems.Thm_APFVoid_what_the_two_held_signs_bring_to_the_inlet_of_096_is_no_sum_of_a_part_for_each_and_no_one_word_can_carry_their_sum_from_these_cuts

set_option autoImplicit false

noncomputable section

namespace Astra.UnitReturn096

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField onlyAtJ zeroJ madeSecondF)

open TwoWays (Joint2 gainSecond)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open TicksBeforePair (site)

open EmissionMultiplicity (W kept)

open LoadedInlet (fly)

open Seeker.Lineage091 (move91)

open FourPortMerge (takeCol merge)

def value (k : Fin 5) : ℤ := (k.val:ℤ)-2

def oddArm (k : Fin 5) : Bool := k=1 || k=3

def outLaps (k : Fin 5) := if oddArm k then 4 else 2

def backLaps (k : Fin 5) := if oddArm k then 2 else 4

def port (k : Fin 5) : V3 := ![HeldPortFlight.position 0,⟨0,-2,2⟩,
  HeldPortFlight.position 1,⟨0,2,2⟩,HeldPortFlight.position 2] k

def pick (k : Fin 5) : Fr gTwo gTwo := .grid _ (.mk (0,0) false (port k) true)

def leg (n : ℕ) (f : Fr gTwo gTwo) := (EmissionMultiplicity.run n).append (.single f)

def circuit (k : Fin 5) := (leg (outLaps k) (pick k)).append (leg (backLaps k) takeCol)

def taken (k : Fin 5) := act (pick k) (move91^[outLaps k] kept)

def returned (k : Fin 5) := act takeCol (move91^[backLaps k] (taken k))

def twice (k : Fin 5) := act takeCol (move91^[4] (returned k))

def inlet (n : ℤ) : Joint2 := (⟨0,16*n,0,0⟩,⟨-32,0,0,0⟩)

def packet (k : Fin 5) : Joint2 := if oddArm k then
    (⟨16*value k,0,0,0⟩,⟨0,32,0,0⟩)
  else (⟨0,4*value k,0,0⟩,⟨-8,0,0,0⟩)

def final (n : ℤ) : Joint2 := (⟨0,64*n,0,0⟩,⟨-128,0,0,0⟩)

def row (F : JField) := ∀ p, p ≠ site → ∀ q, F p q = zeroJ

def fees (k : Fin 5) := insert (inlE gTwo (TiedGrid.wayRec false (0,0) (port k) true))
    (insert (inlE gTwo (TiedGrid.wayRec false (0,0) site true)) keys)

end Astra.UnitReturn096
