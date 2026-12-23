/-
name: APFSEO_TheWiresIntoTheLoopRoundItAndOutOfIt
title: The wires into the loop round it and out of it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What has to survive a turn?" (Closet apf-seo/time-retaining-phase-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: fixedW, enter, spin, repeatFull, stay, leave. Lists of chosen gates.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheLoopOfTwoStatesWithAllGatesAlikeAndTheWaysOutOfIt
import Theorems.Thm_APFSEO_Crossed_back_at_the_first_chance_and_then_refreshed_all_together_two_starts_half_a_turn_apart_come_to_the_same_state_and_yet_both_outputs_go_on_changing_at_every_round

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

def fixedW (l : List (Fin 8 → Bool)) : List Lead := l.map mask

def enter : List Lead := crossAt 1 ++ fixedW (List.replicate 4 full)

def spin (s : Room) := runAt (gate (mask full)) s

def repeatFull (n : ℕ) := List.replicate n (mask full)

def stay (n : ℕ) := enter ++ repeatFull n

def leave (n : ℕ) (b : Bool) := stay (2*n) ++ fixedW (exitList b)

end PhaseRetention
