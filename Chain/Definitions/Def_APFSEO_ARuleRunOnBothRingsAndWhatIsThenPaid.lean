/-
name: APFSEO_ARuleRunOnBothRingsAndWhatIsThenPaid
title: A rule run on both rings and what is then paid
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Common rotation of the raw form" (Closet apf-seo/time-common-rotation-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: together, wires, roomAt, wordAt, settledBill, exchange, onEqual. And a rule for the pair that treats the rings alike.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheEighteenCellsAsATableAndTheExpressionOfATable
import Definitions.Def_APFSEO_ARuleOfThePresentStateAndAReturnWithOneCrossingOfTheDrive
import Theorems.Thm_APFSeeker_For_every_table_that_sends_the_eighteen_cells_to_new_ones_there_is_one_free_wire_on_the_live_service_that_does_it_with_the_listed_cells_and_the_grid_as_they_were
import Theorems.Thm_APFSEO_If_a_ring_goes_by_a_rule_of_its_present_state_and_from_every_settled_start_comes_to_rest_with_its_drive_crossed_a_single_time_the_rule_is_the_ordinary_turn_of_five_steps

set_option autoImplicit false

namespace RawOrbit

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

open Seeker.Prediction312 (respects)

open Seeker.Families090 (cellTest90 cellTestKeys90 cellTestRuns90)

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}

open Balance365 (Policy control Future pair profile_iff universal)

/-- A policy sees just the current two raw states. -/
def together (f : St → St) : Policy := fun u => (f u.1,f u.2)

def wires (f : St → St) (n : ℕ) := List.replicate n (control (together f))

def roomAt (s : Room) (f : St → St) (n : ℕ) := actW s (wires f n)

def wordAt (w : Local) (f : St → St) (n : ℕ) := w.append (appendW (wires f n))

def settledBill (C : NNReal) (hr : Respects C) (x : Room) (w : Local) (s : Room)
    (f : St → St) (m : ℕ) :=
  paid C hr x (wordAt w f m) (roomAt s f m) ∧ charge (wordAt w f m) = keys ∧
  ∀ ε, bill86 ε (wordAt w f m) = 3*ε

/-- The equality constraint at a tie applies even to policies consulting both banks. -/
def exchange (F : Policy) := ∀ z, F z.swap = (F z).swap

def onEqual (F : Policy) (a : St) := (F (a,a)).1

end RawOrbit
