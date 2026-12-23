/-
name: APFSEO_HistoriesInWhichOneFixedOrderKeepsOppositeStartsApartAtEachCrossing
title: Histories in which one fixed order keeps opposite starts apart at each crossing
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When do two update orders count as the same turn?" (Closet apf-seo/time-one-step-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Kept. No end and no agreement is put in.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_OneHoldThatGivesTheResultOnAStartAndOnItsOpposite
import Theorems.Thm_APFSEO_On_a_history_of_safe_crossings_either_order_keeps_two_opposite_starts_apart_exactly_when_the_next_crossing_is_allowed_and_the_paid_service_can_make_such_a_history
import Theorems.Thm_APFSEO_One_hold_of_the_outputs_gives_what_one_fixed_order_does_to_two_opposite_starts_exactly_when_the_crossing_is_allowed_and_then_it_is_the_second_rings_quarter_turn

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

/-- The local rule tests just one fixed schedule at each proposed crossing.
    No target phase, agreement, settlement, or order-independence clause. -/
inductive Kept (u : St) : ℕ → St → Prop where
  | start : held u → Kept u 0 u
  | gate {n : ℕ} {x : St} {v : Gates} :
      Kept u n x → TurnsSome x.1 x.2 v → Kept u n (x.1,v)
  | cross {n : ℕ} {x : St} {b : Bool} :
      Kept u n x → uptake x → faithful b x → Kept u (n+1) (CompletionStudy.flip x)

variable {t : Room} {v : Local}

end OneStep
