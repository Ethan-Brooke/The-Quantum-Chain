/-
name: APFSEO_TheDrawnCellsAsTheTestAndTheGateAsTheAnswer
title: The drawn cells as the test and the gate as the answer
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What has to survive a turn?" (Closet apf-seo/time-retaining-phase-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: drawn, gateAnswer, pairWord, profile. And all the words that a state allows.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheWiresIntoTheLoopRoundItAndOutOfIt
import Definitions.Def_APFSEO_ReadingAPairOfDistinctionsAfterEachOfTheTwoOrders
import Theorems.Thm_APFSEO_On_the_paid_service_that_loop_runs_for_any_number_of_rounds_with_the_task_kept_and_either_settled_end_is_then_a_paid_end_at_the_same_bill
import Theorems.Thm_APFSEO_If_two_held_distinctions_that_re_enter_and_start_opposed_can_still_be_told_after_each_of_the_two_orders_then_the_crossing_passes

set_option autoImplicit false

namespace PhaseRetention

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

/-- Use the two listed drawings as the allowed-state test. This choice
    by itself does not declare the refresh the occupant's own step. -/
def drawn (i : Fin 2) (t : Room) := value (t.2.1 i) = true

def gateAnswer (j : Fin 8) (t : Room) := (bank t.2 1).2 j

def pairWord := [true,false,false,false,false,true,false,false,false,false].map (wire 1)

def profile (s : Room) := APFMark.Words.InClass G s.2

end PhaseRetention
