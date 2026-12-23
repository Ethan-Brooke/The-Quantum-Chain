/-
name: APFVoid_HistoriesOfTwoRoutesOn096TheirCountsAndTheQuestionsAskedOfThem
title: Histories of two routes on 096, their counts, and the questions asked of them
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, two held routes, Closet void/held-route-counts-096, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 block, advance, trial: a lap of the one way or of the other, what it does, and a list of them after the service. field, room: the state after so many of each. aCount, bCount, net: the counts and their difference. probe,
 place, count, askHome: the questions. same: every paid future agrees.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheOutermostPlacesTheTwoWaysReachOnTheGridAndALapOfEach
import Theorems.Thm_APFVoid_each_lap_of_either_of_the_two_ways_moves_the_outermost_place_it_reaches_by_one_along_the_diagonal_and_the_joint_there_is_not_blank

set_option autoImplicit false

noncomputable section

namespace Astra.TwoRouteCounts096

open APFPaper6 APFPaper6.TurnRule3 APFOne APFPaper1.Continuation

open TwoWaysGrid (JField zeroJ)

open Astra.RouteRim096

open TicksBeforePair (site)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Astra.EmissionMultiplicity (W kept source)

def block : Bool → W
  | true => TicksAsWords.ticksFirst APFMark.Inside.twoModulators (0,0) 3
  | false => Seeker.Lineage091.flightWord91

def advance (k : Bool) (x : Room) : Room :=
  ((x.1.1,(if k then firstLap else secondLap) x.1.2),x.2)

def field (a b : ℕ) : JField := firstLap^[a] (secondLap^[b] kept.1.2)

def room (a b : ℕ) : Room := ((kept.1.1,field a b),kept.2)

/-- Lists are stored latest block first. Every offered block returns to gTwo. -/
def trial : List Bool → W
  | [] => Astra.EmissionMultiplicity.serviceRun 0
  | k::l => (trial l).append (block k)

def aCount : List Bool → ℕ
  | [] => 0
  | true::l => aCount l+1
  | false::l => aCount l

def bCount : List Bool → ℕ
  | [] => 0
  | true::l => bCount l
  | false::l => bCount l+1

def probe (way : Bool) (p : V3) (s : Bool) : Fr gTwo gTwo := .grid _ (.mk (0,0) way p s)

def place (way : Bool) (n : ℕ) := diagonal (if way then (n:ℤ) else -(n:ℤ))

def count (way : Bool) (a b : ℕ) := if way then a else b

/-- The complete paid future, including the original service and all route blocks. -/
def same (C : NNReal) (l m : List Bool) : Prop := ∀ {g : Ctx} (w : Word Fr gTwo g),
    InClass C gTwo source ⟨g,(trial l).append w⟩ ↔ InClass C gTwo source ⟨g,(trial m).append w⟩

def net (l : List Bool) : ℤ := (aCount l : ℤ) - bCount l

/-- Reuse the original, already booked opposed-pair making at home. -/
def askHome : Fr gTwo gTwo := .grid _ (.mkPair (0,0) site false)

end Astra.TwoRouteCounts096
