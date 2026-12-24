/-
name: APFSEO_AListOfSevenRefreshesReadForwardOrBackward
title: A list of seven refreshes read forward or backward
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When do two update orders count as the same turn?" (Closet apf-seo/time-one-step-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: driveMask, restMask, requests, back, signedStep, exitPhase, routed. The two gates at the input first or last.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_HistoriesInWhichOneFixedOrderKeepsOppositeStartsApartAtEachCrossing
import Theorems.Thm_APFSEO_If_each_crossing_wakes_the_ring_and_one_fixed_order_keeps_opposite_starts_apart_the_ring_settles_to_its_count_of_knocks_and_on_the_service_this_is_seen_in_what_may_follow

set_option autoImplicit false

namespace OneStep

open PhaseRetention

open Blank362 (branch offered available answer sameFutures forecast_ready)

open APFSib.HeldRingWorld (Hold)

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

open APFSib.Basement (HeldOnD ReEnters)

open WireCheck (Mem G)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

open APFSib.MobiusOccupant.ContextHoldReach (mono cknock)

/-- Split the two drive-sensitive gates from the remaining six. -/
def driveMask : Fin 8 → Bool := fun i => decide (i.val = 0 ∨ i.val = 4)

def restMask : Fin 8 → Bool := fun i => !driveMask i

def requests (b : Bool) : List Blank362.Selection :=
  if b then [restMask,full,full,full,full,full,driveMask]
  else [driveMask,full,full,full,full,full,restMask]

def back : Hold 2 := ⟨1,fun i => decide (i = 1),fun _ => false⟩

def signedStep (b : Bool) := if b then RingExperiment.turn else back

def exitPhase (z : St) (b : Bool) := if b then twin z else z

def routed (b : Bool) := crossAt 1 ++ fixedW (requests b)

end OneStep
