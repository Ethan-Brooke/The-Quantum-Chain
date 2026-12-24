/-
name: APFVoid_TheRowsOfTheWholeFieldOn096AndTheHeadingsThatReachTheSignal
title: The rows of the whole field on 096, and the headings that reach the signal
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, three against one, Closet void/three-against-one-096, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 row, base, transfer, seedAt, seedValue: a row of the field at any first place, and what it holds along the two histories. nil4, pulse, lap: as in the file before. word: the history and one mark. endPoint, stepAlong, lapAlong,
 weight: where a choice of headings ends, and what it brings.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoHistoriesOn096OneOfThreeLikeRoutesAndOneOfOneOppositeRoute
import Definitions.Def_APFVoid_TheThreeRoutesOf096TheirFilterAndTheWordsOfTheTwoPreparations
import Theorems.Thm_APFVoid_on_096_three_like_routes_and_one_opposite_arrive_in_the_ratio_minus_three_to_one_with_one_bill_and_one_later_question_tells_them_apart_unless_first_set_alone
import Theorems.Thm_APFVoid_on_096_one_opposite_pair_of_routes_is_removed_from_a_completed_reading_with_the_same_room_the_same_bill_and_the_same_paid_futures

set_option autoImplicit false

noncomputable section

namespace Astra.WholeFieldRead096

open APFPaper6 APFPaper6.TurnRule3 APFPaper1.Continuation APFOne

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Lineage091 (move91 flightWord91)

open Astra.EmissionMultiplicity Astra.ThreeAgainstOne096

def nil4 : Num4 := ⟨0,0,0,0⟩

def pulse (q : V3) (v : Num4) : Row := fun p => if p=q then v else nil4

def lap (f : Row) : Row := MarkGrid.tickField 0 (MarkGrid.tickField 2 (MarkGrid.tickField 1 f))

def row (s : Room) (p : V3) (lower : Bool) : Row :=
  fun q => if lower then (s.1.2 p q).2 else (s.1.2 p q).1

def base (home lower : Bool) : Num4 := if home then
  (if lower then ⟨0,4,0,0⟩ else ⟨0,0,0,-4⟩) else nil4

def transfer (a b : V3) (forward : Bool) (v : Num4) :=
  MarkWorld.partOn forward (lap (pulse a v) b)

def seedAt (v : Num4) (single : Bool) :=
  let h := transfer site high true v
  let b := transfer high site false h
  let l := transfer site low true b
  let back := transfer low site false l
  transfer site (port single) true back

def seedValue (home lower single : Bool) : Num4 :=
  if home then
    (if lower then (if single then ⟨-4,0,0,0⟩ else ⟨0,-4,0,0⟩)
     else (if single then ⟨0,4,0,0⟩ else ⟨-4,0,0,0⟩))
  else nil4

def word (single : Bool) := (Flight (arrived single)).word.append (.single (make detector false))

open Astra.OppositeDeletion096 (Triple placeLap straight survivor plusRoute minusRoute)

def endPoint (start : V3) (x y z : Triple) :=
  placeLap x.2.2 y.2.2 z.2.2 (placeLap x.2.1 y.2.1 z.2.1 (placeLap x.1 y.1 z.1 start))

def stepAlong (side : Bool) (v : Num4) := MarkWorld.partOn side (MarkWorld.relay v)

def lapAlong (side : Bool) (v : Num4) := stepAlong true (stepAlong true (stepAlong side v))

def weight (single : Bool) (y : Triple) :=
  lapAlong y.2.2 (lapAlong y.2.1 (lapAlong y.1 (seedValue true false single)))

end Astra.WholeFieldRead096
