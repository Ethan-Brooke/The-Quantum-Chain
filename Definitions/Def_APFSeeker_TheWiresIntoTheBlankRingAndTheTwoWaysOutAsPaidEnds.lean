/-
name: APFSeeker_TheWiresIntoTheBlankRingAndTheTwoWaysOutAsPaidEnds
title: The wires into the blank ring and the two ways out as paid ends
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 362 (Closet seeker/362), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: stem, lastThree, Returns, Fork. From one cut.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_ListsOfGatesToRefreshAndTheTwoWaysOutOfTheBlankRing
import Theorems.Thm_APFSeeker_One_fixed_list_blanks_a_ring_crossed_back_after_one_change_from_every_settled_start_and_from_the_blank_ring_two_lists_of_three_lead_to_two_settled_ends

set_option autoImplicit false

namespace Blank362

open CausalOrder

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf knockSecondWire)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Meet317

open APFBuilder.OccupantRebuilt (ringsOf ofMarks)

open RawRotation (PairState)

open WireCheck (tracks raw raw_out)

open ReentryStudy OwnMotion ServedStudy CompletionStudy

open APFSib.E4AsWritten (TurnsSome)

open APFPaper5.K1.SideAndRing (knock St)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

def stem (n : ℕ) : List Lead := crossAt 1 ++ (enter ++ delay n).map mask

def lastThree (b : Bool) : List Lead := (exitMasks b).map mask

def Returns (C : NNReal) (hr : Respects C) (x : Room) (v : Local) (t : Room)
    (b : Bool) (d : Bool) : Prop :=
  let l := lastThree b
  let y := actW t l
  Executes step (appendW l) t y ∧ charge (appendW l) = ∅ ∧
    paid C hr x (v.append (appendW l)) y ∧
    bank y.2 0 = bank t.2 0 ∧ bank y.2 1 = target d b ∧
    (bank y.2 1).2 3 = (d == b)

/-- Same intermediate ROOM, no change of drive and no price reset.
    The two exits are separate available continuations. -/
def Fork (C : NNReal) (hr : Respects C) (x : Room) (w : Local) (s : Room) (n : ℕ) : Prop :=
  let t := actW s (stem n)
  let v := w.append (appendW (stem n))
  let d := (bank s.2 1).1
  Active C hr x v t ∧ ¬paid C hr x v t ∧ bank t.2 0 = bank s.2 0 ∧
  bank t.2 1 = (d,dark) ∧ (∀ b, Returns C hr x v t b d) ∧
  let a := bank (actW t (lastThree false)).2 1
  let c := bank (actW t (lastThree true)).2 1
  c = knock (knock a) ∧ c.2 3 ≠ a.2 3

open Seeker.Prediction312 (respects)

open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)

end Blank362
