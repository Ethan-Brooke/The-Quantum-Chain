/-
name: APFSEO_AWireThatLetsOnlyChosenGatesOfTheSecondRingGo
title: A wire that lets only chosen gates of the second ring go
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When can the ring cross again?" (Closet apf-seo/time-causal-order-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: part, mask, selectMove, actual. The others are copied.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ASecondCrossingAfterSomeChangesAndTheRunsThatCanFollowIt
import Definitions.Def_APFSEO_OneWireRepeated
import Theorems.Thm_APFSEO_Crossed_back_after_one_or_two_changes_or_after_three_from_two_of_the_four_starts_a_ring_can_end_in_either_of_two_settled_states_by_the_order_in_which_its_gates_go
import Theorems.Thm_APFSEO_After_a_paid_service_the_self_timed_wire_gives_one_common_turn_at_every_fifth_use_on_both_original_launches_and_beside_it_the_way_back_is_allowed_at_the_same_whole_bill

set_option autoImplicit false

namespace CausalOrder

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

/-- Read the actual second ring equations on any selected gates.
    All other cells are copied. -/
def part (b : Bool) : Lead := if b then refreshAt 1 else idle

def mask (q : Fin 8 → Bool) : Lead :=
  (idle.1,fun j => if h : 10 ≤ j.val ∧ j.val < 18 then
    (part (q ⟨j.val - 10,by omega⟩)).2 j else idle.2 j)

def selectMove (u v : Gates) : Lead := mask (fun i => decide (v i ≠ u i))

def actual (r : ℕ → Gates) (n : ℕ) := (List.range n).map fun i => selectMove (r i) (r (i+1))

end CausalOrder
