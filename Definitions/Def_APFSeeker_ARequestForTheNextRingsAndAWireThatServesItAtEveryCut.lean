/-
name: APFSeeker_ARequestForTheNextRingsAndAWireThatServesItAtEveryCut
title: A request for the next rings and a wire that serves it at every cut
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 365 (Closet seeker/365), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: OnGrid, Consistent, Implements. On one grid.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheEighteenCellsAsATableAndTheExpressionOfATable
import Definitions.Def_APFSeeker_OneRoundOfBothRingsAtOnce
import Theorems.Thm_APFSeeker_For_every_table_that_sends_the_eighteen_cells_to_new_ones_there_is_one_free_wire_on_the_live_service_that_does_it_with_the_listed_cells_and_the_grid_as_they_were
import Theorems.Thm_APFSeeker_Both_rings_can_go_one_round_in_one_free_wire_and_the_same_is_had_by_the_one_and_then_the_other_if_nothing_looks_between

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

variable {y : Room}

/-- A cut over a specified grid and book. No settlement requirement. -/
def OnGrid (C : NNReal) (hr : Respects C) (x base : Room) (w : Local) (s : Room) :=
  Active C hr x w s ∧ s.1 = base.1

/-- Desired next bank contents can depend on the whole history. -/
def Consistent (C : NNReal) (hr : Respects C) (x base : Room)
    (D : Local → St × St) : Prop :=
  ∀ w s v t, OnGrid C hr x base w s → OnGrid C hr x base v t →
    Future C x w x v → D w = D v

/-- A physical implementation is one and the same guarded wire, including
    its actual execution and full spent-prefix admission at every such cut. -/
def Implements (C : NNReal) (hr : Respects C) (x base : Room)
    (D : Local → St × St) (f : Lead) : Prop :=
  charge (wireAt (gate f)) = ∅ ∧
  ∀ w s, OnGrid C hr x base w s →
    Active C hr x (pass w f) (put s f) ∧
    (put s f).1 = s.1 ∧ (put s f).2.1 = s.2.1 ∧ pair (put s f) = D w

open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)

end Balance365
