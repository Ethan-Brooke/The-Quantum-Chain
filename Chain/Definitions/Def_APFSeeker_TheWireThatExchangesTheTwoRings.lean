/-
name: APFSeeker_TheWireThatExchangesTheTwoRings
title: The wire that exchanges the two rings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 365 (Closet seeker/365), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: switchBanks, pass, put. Drives and gates together.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_AllTheLaterWordsOfTwoHistoriesAndThePairOfRingsAtACut
import Theorems.Thm_APFSeeker_Two_cuts_of_the_live_service_on_one_grid_allow_the_same_later_words_exactly_when_all_eighteen_cells_of_the_two_rings_agree_settled_or_not

set_option autoImplicit false

namespace Balance365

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

/-- Exchange both drives and the two banks of eight gates, keeping
    the listed positions. The active guard makes this a native wire. -/
def switchBanks : Lead :=
  (idle.1, fun j => if j.val < 9 then .var (11 + j.val) else .var (j.val - 7))

def pass (w : Local) (f : Lead) := w.append (wireAt (gate f))

def put (s : Room) (f : Lead) := runAt (gate f) s

end Balance365
