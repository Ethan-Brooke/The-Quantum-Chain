/-
name: APFSEO_AReturnThatOneHoldGivesForEverySettledStart
title: A return that one hold gives for every settled start
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When do two update orders count as the same turn?" (Closet apf-seo/time-one-step-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: uniformReturn. Compared with the ring as it was after one crossing.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_AListOfSevenRefreshesReadForwardOrBackward
import Theorems.Thm_APFSEO_Both_starts_can_be_prepared_from_one_paid_cut_and_after_two_changes_a_return_can_undo_itself_though_neither_of_the_two_mirror_orders_does
import Theorems.Thm_APFSEO_One_list_of_refreshes_and_the_same_list_backwards_take_the_second_ring_to_two_settled_ends_half_a_turn_apart_both_are_holds_that_go_with_the_common_turn_and_both_are_paid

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

/-- One fixed reference and one signed output action for all settled
    data starts. Compare with the completed first response. -/
def uniformReturn (r : St) (F : St → St) :=
  held r ∧ (∀ z, held z → held (F z) ∧ (F z).1 = z.1) ∧
  ∃ g : Hold 2, ∀ z, held z → g.act (pair r (knock z)) = pair r (F z)

end OneStep
