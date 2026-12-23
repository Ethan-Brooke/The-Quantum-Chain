/-
name: APFSEO_TheTwoOrdersAfterAnEarlyCutAndTheRoomWithLinksLaidOnIt
title: The two orders after an early cut and the room with links laid on it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can a broken echo decide when the ring turns?" (Closet apf-seo/time-echo-timing-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: order, cut, launch. For either served setting.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_the_detector_history_is_one_executed_extension_of_the_original_writer
import Theorems.Thm_APFSib_the_echo_breaks_one_quarter_turn_on_one_link_two_places_from_the_start_spoils_the_echo_after_two_rounds_and_the_same_turn_past_the_reach_does_not
import Theorems.Thm_APFSeeker_a_fixed_successful_word_cannot_route_the_held_mark_into_the_traveling_field
import Theorems.Thm_APFSib_other_reflections_only_an_exchange_of_two_axes_restores_the_rounds_order_turning_some_axes_back_carries_no_tick_and_no_exchange_keeps_a_nudge
import Definitions.Def_APFSEO_AReturnThatOneHoldGivesForEverySettledStart
import Theorems.Thm_APFSEO_A_return_that_one_hold_gives_with_a_fixed_ring_for_reference_changes_nothing_or_is_half_a_turn_and_the_third_mark_re_enters_exactly_in_the_second_case

set_option autoImplicit false

namespace EchoTiming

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

open APFPaper6 APFPaper6.TurnRule3 APFOne.Quarter

open APFOne.TubeForm (tubeFormLinks)

open APFSib.Undoing (nudgedTube)

open Seeker.TrialField140 (liftRoom)

open Seeker.Trial142 (served reached flight)

open Seeker.Link226 (near echo table arrive finish)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

open Seeker.Prediction312 (respects)

open Blank362 (screen interruption early)

open Seeker.Families090 (cellTestKeys90)

open Seeker.TrialField140 (noFirst liftRun)

def order (k : Fin 2) (o : Bool) : Local :=
  branch ((wholeWord k).append (appendW early)) o

noncomputable def cut (k : Fin 2) (o : Bool) : Room :=
  actW (actW (served k) early) (offered o)

noncomputable def launch (L : LinksQ) (b : Bool) :=
  liftRoom L (start site b named83)

end EchoTiming
