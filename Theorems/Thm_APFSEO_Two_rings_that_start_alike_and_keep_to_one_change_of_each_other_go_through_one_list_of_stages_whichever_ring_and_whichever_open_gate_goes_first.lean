/-
name: APFSEO_Two_rings_that_start_alike_and_keep_to_one_change_of_each_other_go_through_one_list_of_stages_whichever_ring_and_whichever_open_gate_goes_first
title: Two rings that start alike and keep to one change of each other go through one list of stages, whichever ring and whichever open gate goes first
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can two interacting rings remember a common origin?" (Closet apf-seo/time-shared-origin-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. launch, finish: where the list begins and ends.
 2. complete: from each stage every choice leads to the next.
note: The guard on the contact and when it is tried are supplied. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheStagesOfTwoRingsThatStartedAlike
import Theorems.Thm_APFSEO_The_same_eight_gate_changes_on_two_rings_either_settle_both_or_leave_both_running_for_as_long_as_one_likes_by_whether_one_contact_was_missed_with_all_sixteen_gates_alike
import Definitions.Def_APFSEO_BothRingsSettledAndTheEightChangesWithOneContactMissedOrNot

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

theorem launch (a : St) (h : held a) :
    layer (branchOf a) (roundsLeft a) (fire (a,a)) ∧
    roundsLeft a ≤ capRows (branchOf a) := by
  rcases four _ h with rfl|rfl|rfl|rfl <;> decide +kernel

theorem finish {f : Bool} {u : Rings} (a : layer f 0 u) :
    u = (lastPhase f,lastPhase f) ∧ jointRest u := by
  obtain ⟨i,j,rfl⟩ := a
  cases f <;> cases i <;> cases j <;> unfold jointRest <;> decide

theorem complete {f : Bool} {n : ℕ} {u : Rings} (a : layer f (n+1) u)
    (m : n+1 ≤ capRows f) : progresses f n u := by
  obtain ⟨i,j,rfl⟩ := a
  cases f
  · change n+1 ≤ 12 at m
    have bound : n ≤ 11 := by omega
    interval_cases n <;> cases i <;> cases j <;> decide +kernel
  · change n+1 ≤ 4 at m
    have bound : n ≤ 3 := by omega
    interval_cases n <;> cases i <;> cases j <;> decide +kernel

end SharedOrigin
