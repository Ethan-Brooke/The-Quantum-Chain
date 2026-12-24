/-
name: APFVoid_FivePreparationsOfTwoSignsOrNoneOn096AndTheWholeWordOfEach
title: Five preparations of two signs or none on 096, and the whole word of each
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, two held rings into the 096 merge (Closet void/held-rings-into-merge-096), 23 December 2026, message 034; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is
 dropped for that, and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 Offer, seats, ready: the five preparations. route, sum: which offer runs, and the signed sum. start, screen, circuit, word: the whole words. portRead: a port asked again.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoPhasesHeldAtOneCutOf096AndThreeOffersThatAskOfBoth
import Definitions.Def_APFVoid_ThreePortsOfOneFlightOf096AndWhatTheMergeDelivers
import Theorems.Thm_APFVoid_on_096_two_phases_are_held_at_one_cut_and_of_three_fixed_offers_exactly_the_one_that_fits_their_sum_runs_and_wipes_them_before_either_is_read_alone
import Theorems.Thm_APFVoid_on_096_a_packet_picked_at_one_of_three_ports_after_two_laps_comes_through_the_original_merge_as_sixteen_times_minus_two_nought_or_two_beside_one_reference

set_option autoImplicit false

noncomputable section

namespace Astra.HeldIntoMerge

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Frame194 (paired)

open EmissionMultiplicity (W kept source)

open HeldPortGate (base setting initial held count guardWord screened sign)

open HeldPortFlight (position travel finish weight bright ask fees)

open TicksBeforePair (site)

abbrev Offer := Option (Bool × Bool)

def seats : Offer → W
  | none => .nil _
  | some (a,b) => setting a b

def ready : Offer → Room
  | none => initial
  | some (a,b) => held a b

def route : Offer → Fin 3
  | none => 1
  | some (a,b) => count a b

def sum : Offer → ℤ
  | none => 0
  | some (a,b) => sign a + sign b

def start (o : Offer) := base.append (seats o)

def screen (k : Fin 3) := (guardWord k).append HeldRoute096.clean

def circuit (o : Offer) (k : Fin 3) := ((start o).append (screen k)).append (travel k)

def word (o : Offer) := circuit o (route o)

def portRead (j : Fin 3) : W := .single (.grid _ (.rd (0,0) false (position j) true))

end Astra.HeldIntoMerge
