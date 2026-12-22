/-
name: APFVoid_TheTwelveHopPathOfEachHeadingBetweenTheTwoPortsAndTheirSumAsAFieldMap
title: The twelve-hop path of each heading between the two ports, and their sum as a field map
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. headings, itinerary, finish, lastSide, carried: the path, where it ends, on which side, and its coefficient.
 2. branch, InRing, transfer: one heading's map, the generated ring of maps, and the two added.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_grids_own_words_ending_in_their_context_generate_every_move_at_a_pair_of_places_a_round_of_six_hops_returns_a_way_and_four_rounds_give_its_turn_there
import Definitions.Def_APFVoid_TheCellsBetweenTheTwoPortsTheirExchangesAndTheRelayBesideTheNearPort
import Theorems.Thm_APFVoid_three_neighbour_exchanges_the_relay_and_the_same_three_back_make_the_mounted_inlet_whatever_stands_between

set_option autoImplicit false

namespace Astra.WordTransport093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWays (Joint2 jadd quarter)

open TwoWaysGrid (JField zeroJ swapJ madeSecondF)

open GridK4

open TheK4Target (zero4)

open Seeker.Ports093 (port93)

/-- True as the source selects the right port. Each path starts on the
    second way's first axis after the original zero clock, then cycles axes. -/
def headings : Bool → Bool → List Bool
  | false, true => [true,true,true,true,true,false,false,true,false,false,true,true]
  | false, false => [false,true,true,true,true,true,true,true,false,false,true,false]
  | true, true => [true,false,true,true,false,false,false,false,false,false,false,true]
  | true, false => [false,false,true,true,false,true,true,false,false,false,false,false]

def itinerary : Fin 3 → V3 → List Bool → List (V3 × Bool)
  | _, _, [] => []
  | k, p, s :: rest => let q := move k s p; (q,s) :: itinerary (k+1) q rest

def finish : Fin 3 → V3 → List Bool → V3
  | _, p, [] => p
  | k, p, s :: rest => finish (k+1) (move k s p) rest

def lastSide : Bool → List Bool → Bool
  | h, [] => h
  | _, s :: rest => lastSide s rest

def carried : Bool → List Bool → Num4 → Num4
  | _, [], x => x
  | h, s :: rest, x => carried s rest (coef s h x)

/-- One B30 second-way word, taking one input heading through twelve B29 hops. -/
def branch (d h : Bool) (F : JField) :=
  walk2 1 (itinerary 1 (port93 d) (headings d h)) (madeSecondF (port93 d) h F)

abbrev InRing := GenF (fun G => Words1 G ∨ Words2 G)

/-- Recombine the complementary headings using record 207's addition of maps. -/
def transfer (d : Bool) (F : JField) := fadd (branch d true F) (branch d false F)

end Astra.WordTransport093
