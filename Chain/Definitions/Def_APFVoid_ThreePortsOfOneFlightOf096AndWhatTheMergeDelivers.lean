/-
name: APFVoid_ThreePortsOfOneFlightOf096AndWhatTheMergeDelivers
title: Three ports of one flight of 096, and what the merge delivers
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, two held rings into the 096 merge (Closet void/held-rings-into-merge-096), 23 December 2026, message 034; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is
 dropped for that, and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 slot, position, pick, pre, travel: a port, and the flight and merge through it. launch, arrival, finish: the rooms on the way. weight, pulse, output: what stands at the inlet and at home. Supported: a field at one first place only. inspect, ask,
 bright, fees: the later questions and the keys. anyPort, anyOutput, calibration: all four ports.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_FourPacketsBesideTheReferenceAndAFieldTurnedAsAWhole
import Definitions.Def_APFVoid_TwoChoicesHeldOnTwoRingsOf096AndTheOfferThatFitsBoth
import Theorems.Thm_APFVoid_from_one_starting_field_all_the_words_that_end_in_the_four_packet_form_end_in_the_same_four_packets
import Theorems.Thm_APFVoid_on_096_two_choices_held_at_one_cut_on_two_rings_each_send_their_own_lap_and_a_mixed_pair_is_told_from_no_pair_at_the_whole_three_keys

set_option autoImplicit false

noncomputable section

namespace Astra.HeldPortFlight

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField onlyAtJ zeroJ madeSecondF)

open TwoWays (Joint2 gainSecond)

open TicksBeforePair (site)

open Seeker.Dispatch (Room keys)

open Seeker.Lineage091 (move91 lapRuns91)

open OccupiedFlight (charge charge_append)

open EmissionMultiplicity (W kept source)

open FourPortMerge (port merge takeCol)

open LoadedInlet (fly)

def slot (k : Fin 3) : Fin 4 := ![0,1,3] k

def position (k : Fin 3) := port (slot k)

def pick (k : Fin 3) : Fr gTwo gTwo := .grid _ (.mk (0,0) false (position k) true)

def pre (k : Fin 3) : W := (EmissionMultiplicity.run 2).append (.single (pick k))

def travel (k : Fin 3) : W := (pre k).append merge

def launch (k : Fin 3) := act (pick k) (move91^[2] kept)

def arrival (k : Fin 3) := move91^[4] (launch k)

def finish (k : Fin 3) := act takeCol (arrival k)

def weight (k : Fin 3) : ℤ := 2*(k.val : ℤ)-2

def pulse (k : Fin 3) : Joint2 := (⟨0,4*weight k,0,0⟩,⟨-8,0,0,0⟩)

def output (k : Fin 3) : Joint2 := (⟨0,16*weight k,0,0⟩,⟨-32,0,0,0⟩)

def Supported (F : JField) := ∀ p, p ≠ site → ∀ q, F p q = zeroJ

def inspect (front : Bool) : Fr gTwo gTwo :=
  .grid _ (.mk (0,0) true (if front then ⟨1,1,1⟩ else ⟨-1,-1,-1⟩) front)

def ask (front : Bool) : W := (TwoRouteCounts096.block true).append (.single (inspect front))

def bright (k : Fin 3) (front : Bool) := if front then weight k ≠ 2 else weight k ≠ -2

def fees (k : Fin 3) := insert (inlE gTwo (TiedGrid.wayRec false (0,0) (position k) true))
    (insert (inlE gTwo (TiedGrid.wayRec false (0,0) site true)) keys)

/-- All four physical ports on this two-lap flight, including the unused
fourth choice. This checks the scale without assigning a value to a single
member by interpolation. The two middle ports can still charge different keys. -/
def anyPort (i : Fin 4) : Room :=
  act (.grid _ (.mk (0,0) false (port i) true)) (move91^[2] kept)

def anyOutput (i : Fin 4) := act takeCol (move91^[4] (anyPort i))

def calibration (i : Fin 4) : Fin 3 := ![0,1,1,2] i

end Astra.HeldPortFlight
