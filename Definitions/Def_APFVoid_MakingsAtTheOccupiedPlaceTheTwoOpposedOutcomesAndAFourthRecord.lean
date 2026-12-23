/-
name: APFVoid_MakingsAtTheOccupiedPlaceTheTwoOpposedOutcomesAndAFourthRecord
title: Makings at the occupied place, the two opposed outcomes, and a fourth record
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: definitions only.
statement: in words.
 joint, both: the pair at the place, and both opposed outcomes open. make, word: a making there and a run of them. pairKey, oldKeys, wayKey: the records. preservingCounts: the counts of runs that keep both open. fourth, extended,
 readAndKeep: one mark more, and reading it back with the keeper.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFPaper6_the_record_of_the_mark_of_the_pair_is_a_recorded_relation
import Definitions.Def_APFVoid_AnAdmissionRuleThatGoesByTheNumberOfKeptRecordsAndFourTrialsThatReadItsBound
import Theorems.Thm_APFVoid_an_admission_rule_that_goes_by_the_number_of_kept_records_is_fixed_by_one_word_allowed_and_one_more_refused_and_the_original_history_shows_three

set_option autoImplicit false

namespace Astra.SaturationSource097

open APFOne APFOne.OccupiedFlight APFPaper1.Continuation APFPaper6

open APFPaper6.TiedGrid (RecHere canBe allowsHere gainRec)

open APFOne.TicksBeforePair (site)

open APFOne.FirstPairRecord (start)

open Seeker.Contact (Memory)

open Seeker.RingTest (D)

open Seeker.Five097 (packed97)

open Seeker.Chain097 (history97)

open Seeker.Derivation (flatFinish)

open Seeker.Return (satisfies)

open Astra.CapacityReadback097 (Room)

open Astra.SaturatedHistories (LocalWord)

abbrev joint (z : Room) := z.1.2 site site

def both (z : Room) := canBe (joint z) (false,true) ∧ canBe (joint z) (true,false)

def make : RecHere → Fr gTwo gTwo
  | .inl (w,s) => .grid _ (.mk (0,0) w site s)
  | .inr u => .grid _ (.mkPair (0,0) site u)

/-- The last list element acts first, matching the original Paper 6 foldr convention. -/
def word : List RecHere → LocalWord
  | [] => .nil _
  | r :: rs => (word rs).append (.single (make r))

abbrev pairKey : Rec gTwo := .inl (TiedGrid.pairRec (0,0) site false)

abbrev oldKeys : Finset (Rec gTwo) := {pairKey, .inr 0, .inr 1}

abbrev wayKey (w s : Bool) : Rec gTwo := .inl (TiedGrid.wayRec w (0,0) site s)

/-- Counts of complete, raw-executable trials that extend this very preparation by
    occupied-site makings on the same axes and retain both opposed continuations. -/
def preservingCounts (b : Bool) (m : Memory) (x y : D) : Set ℕ :=
  {n | ∃ L z, Executes step (word L) (flatFinish (packed97 x y)) z ∧ both z ∧
    Executes step ((history97 x y).append (word L)) (start site b m) z ∧
    (charge ((history97 x y).append (word L))).card = n}

def fourth (w s : Bool) (m : Memory) := act (make (.inl (w,s))) (flatFinish m)

def extended (x y : D) (w s : Bool) : LocalWord :=
  (history97 x y).append (.single (make (.inl (w,s))))

/-- Read back the new address and run the literal original keeper on the same
    trial. Both reuse booked addresses. The only capacity test is on four keys. -/
def readAndKeep (w s : Bool) : LocalWord :=
  .cons (.grid _ (.rd (0,0) w site s)) (pKeepTwo site).val.2

end Astra.SaturationSource097
