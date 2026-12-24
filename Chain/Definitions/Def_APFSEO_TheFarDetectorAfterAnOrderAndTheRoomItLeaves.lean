/-
name: APFSEO_TheFarDetectorAfterAnOrderAndTheRoomItLeaves
title: The far detector after an order and the room it leaves
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can a broken echo decide when the ring turns?" (Closet apf-seo/time-echo-timing-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: detector, trial, atPort, record. Six ticks, one making and one reading.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_WhetherALaterWordIsAllowedForATableAndAnOrder
import Definitions.Def_APFSEO_WhetherTheEchoComesBackAsItWent
import Theorems.Thm_APFSEO_No_one_fixed_later_word_goes_through_exactly_when_the_order_of_the_ring_matches_the_echo_for_a_word_allowed_on_two_matched_settings_is_allowed_on_the_crossed_ones
import Theorems.Thm_APFSEO_On_two_nominated_tables_of_links_the_far_port_answers_exactly_when_the_echo_does_not_come_back_though_another_broken_echo_is_not_seen_there_at_any_budget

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

open Seeker.Link226 (mk rd addr check cost bit)

open Seeker.Trial142 (flightRun flightCharge)

/-- Use the original make and read at the same port after six ticks. -/
def detector : Local := (flight 6).append check

def trial (k : Fin 2) (o : Bool) := (order k o).append detector

noncomputable def atPort (k : Fin 2) (o : Bool) :=
  reached 6 (liftRoom (table true) (cut k o))

noncomputable def record (k : Fin 2) (o : Bool) := actQO mk (atPort k o)

end EchoTiming
