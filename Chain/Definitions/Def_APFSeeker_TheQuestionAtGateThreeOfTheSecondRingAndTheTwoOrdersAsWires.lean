/-
name: APFSeeker_TheQuestionAtGateThreeOfTheSecondRingAndTheTwoOrdersAsWires
title: The question at gate three of the second ring and the two orders as wires
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 362 (Closet seeker/362), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: screen, answer, offered, branch. After one crossing.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheWiresIntoTheBlankRingAndTheTwoWaysOutAsPaidEnds
import Definitions.Def_APFSeeker_SevenRefreshesAndTheirMirrorAndWhatTheThirdMarkReadsAfterEach
import Theorems.Thm_APFSeeker_On_both_original_launches_the_paid_service_runs_a_ring_into_the_blank_state_and_out_by_either_list_and_the_two_ends_are_paid_at_one_bill_and_half_a_turn_apart
import Theorems.Thm_APFSeeker_On_a_reached_history_a_crossing_is_safe_exactly_when_it_wakes_the_ring_and_two_fixed_mirror_orders_of_seven_refreshes_end_with_the_same_third_mark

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

open Seeker.Families090 (cellTest90 cellTestKeys90 cellTestRuns90)

/-- Gate 3 of bank 1 has interior address 9+1+3 = 13. -/
def screen : Local := cellTest90 13

def answer (C : NNReal) (x : Room) (v : Local) : Prop :=
  InClass C gTwo x ⟨gTwo,v.append screen⟩

def offered (b : Bool) : List Lead := wire 1 true :: (schedule b).map mask

def branch (w : Local) (b : Bool) : Local := w.append (appendW (offered b))

end Blank362
