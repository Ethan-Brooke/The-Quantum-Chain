/-
name: APFSEO_TheStagesOfTwoRingsThatStartedAlike
title: The stages of two rings that started alike
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can two interacting rings remember a common origin?" (Closet apf-seo/time-shared-origin-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: row, capRows, lastPhase, branchOf, roundsLeft, layer, (an instance), other, hit, progresses, (an instance). By how many pairs of changes are left.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_BothRingsSettledAndTheEightChangesWithOneContactMissedOrNot
import Theorems.Thm_APFSEO_The_same_eight_gate_changes_on_two_rings_either_settle_both_or_leave_both_running_for_as_long_as_one_likes_by_whether_one_contact_was_missed_with_all_sixteen_gates_alike

set_option autoImplicit false

namespace SharedOrigin

open PhaseRetention

open Blank362 (branch offered available answer sameFutures forecast_ready)

open APFSib.HeldRingWorld (Hold)

open CausalOrder

open LawsOfForm APFPaper1.Continuation

open APFOne hiding St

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

open APFSib.Basement (HeldOnD ReEnters)

open WireCheck (Mem G)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

open Seeker.Prediction312 (respects)

open ContactStudy (Rings pendingBit allow checkedRoute trigger relay receptive reached)

open SerialContact (Click fire run valid advance moves misses path countA countB jointRest)

open ContactStudy (rings)

/-- Two tracks of the prompt-contact experiment. k counts pairs of
    effective changes still to go. The auxiliary bit allows every
    intermediate gate choice independently on the two sides. -/
def row : Bool → ℕ → Bool → St
  | true, k, _ => pulse (4-k) z3
  | false, 12, _ => pulse 0 z0
  | false, 11, _ => pulse 1 z0
  | false, 10, _ => pulse 2 z0
  | false, 9, _ => trigger (pulse 3 z0)
  | false, 8, false => pulse 0 z1
  | false, 8, true => (true,![false,false,false,true,false,true,true,false])
  | false, 7, false => pulse 1 z1
  | false, 7, true => (true,![false,true,false,true,false,true,true,false])
  | false, 6, false => pulse 2 z1
  | false, 6, true => (true,![false,true,false,true,false,true,false,false])
  | false, 5, _ => pulse 3 z1
  | false, k, _ => pulse (4-k) z2

def capRows (f : Bool) := if f then 4 else 12

def lastPhase (f : Bool) := if f then z0 else z3

def branchOf (a : St) : Bool := !(a.2 3) && a.2 7

def roundsLeft (a : St) : ℕ :=
  if a.2 7 then 4 else if a.2 3 then 8 else 12

def layer (f : Bool) (n : ℕ) (u : Rings) :=
  ∃ i j : Bool, u = (row f n i,row f n j)

instance (f : Bool) (n : ℕ) (u : Rings) : Decidable (layer f n u) := by
  unfold layer; infer_instance

def other (b : Fin 2) : Fin 2 := if b = 0 then 1 else 0

def hit (b : Fin 2) (i : Fin 8) : Click := (b,i,false)

def progresses (f : Bool) (n : ℕ) (u : Rings) :=
  ∀ b : Fin 2, (∃ i, moves u (hit b i) = true) ∧
    ∀ i, moves u (hit b i) = true →
      (∃ j, moves (advance u (hit b i)) (hit (other b) j) = true) ∧
      ∀ j, moves (advance u (hit b i)) (hit (other b) j) = true →
        layer f n (advance (advance u (hit b i)) (hit (other b) j))

instance (f : Bool) (n : ℕ) (u : Rings) : Decidable (progresses f n u) := by
  unfold progresses; infer_instance

end SharedOrigin
