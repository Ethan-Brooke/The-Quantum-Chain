/-
name: APFSEO_TheListOfWiresUpToASecondCrossingAndWhatCanBeReachedAfterIt
title: The list of wires up to a second crossing and what can be reached after it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When can the ring cross again?" (Closet apf-seo/time-causal-order-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: leadIn, crossAt, Reaches. With the first ring as it was.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_AWireThatLetsOnlyChosenGatesOfTheSecondRingGo
import Definitions.Def_APFSEO_TheNineStatesByTheirPlaceInTheChainAndThePendingChange
import Theorems.Thm_APFSEO_On_the_live_service_any_chosen_gates_of_the_second_ring_can_go_by_one_free_wire_so_every_run_of_changes_is_run_there_step_by_step_with_the_first_ring_still
import Theorems.Thm_APFSEO_After_the_one_safe_early_crossing_one_pending_change_and_a_chain_of_four_can_go_in_any_order_but_that_the_last_of_the_chain_waits_for_the_pending_one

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

def leadIn (k : ℕ) : List Bool := [true] ++ List.replicate k false ++ [true]

def crossAt (k : ℕ) := (leadIn k).map (wire 1)

def Reaches (C : NNReal) (hr : Respects C) (x : Room) (w : Local) (s : Room)
    (k : ℕ) (z : St) : Prop :=
  ∃ l : List Lead,
    let v := crossAt k ++ l
    let t := actW s v
    Executes step (appendW v) s t ∧ charge (appendW v) = ∅ ∧
    paid C hr x (w.append (appendW v)) t ∧
    bank t.2 0 = bank s.2 0 ∧ bank t.2 1 = z

end CausalOrder
