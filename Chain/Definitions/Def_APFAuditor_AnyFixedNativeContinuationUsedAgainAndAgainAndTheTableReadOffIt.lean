/-
name: APFAuditor_AnyFixedNativeContinuationUsedAgainAndAgainAndTheTableReadOffIt
title: Any fixed native continuation used again and again, and the table read off it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 236, 21 December 2026, Closet auditor/236; research, carried under record 196. Definitions are placed apart from theorems. One proof step is done by counting, in place of a raised limit. No statement is changed.
status: definitions only.
statement: in words.
 path: the word after each knock setting of the series. accepts: it runs over one grid, and is back after four cuts and not after two. partialGraph, seenHere: what it does to settings, in general and on the one run.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_WhatPassingTheOneSeriesGivesForTheJoint
import Theorems.Thm_APFAuditor_on_both_original_launches_a_receiver_that_passes_the_one_series_has_the_classes_of_the_product_one_shared_turn_and_one_reading_of_sums

set_option autoImplicit false

namespace Seeker.Audit236

open Seeker.Cancel321

open Seeker.Effects321 Seeker.Duty321

open Seeker.Trial320

open Seeker.Other319 (mirror lead)

open Seeker.Serial319 (fine doubleRoom doubleWord)

open Seeker.Pack320 Seeker.Meet317

open Seeker.Close318

open APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316

open Seeker.Reuse116 (remaining)

open Seeker.Families090 (cellTest90)

open Astra.RecordRefinement316 Astra.Apparatus316

open APFSib.JointSheets

open Seeker.Frame194 (swapCtx exchangeRoom)

variable {t : Room} {v : Offer}

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)

open APFOne.OccupiedFlight (charge charge_append)

open APFOccupant.AnyRings APFOccupant.RingWords

open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)

open Seeker.Pair083 (named83)

open Seeker.Return (cls satisfies)

open Seeker.Price086 (bill86)

variable {y : Room}

open Whole335 Cycle326 Contact326

open Inside335

/-- This time u is any common original native continuation. No table or
    expression for its action is supplied. Start from a paid resting pair. -/
def path (u w : Offer) (n : ℕ) :=
  (tape.take n).foldl (fun v m => (Feed335.setup false m v).append u) (w.append u)

def accepts (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room)
    (u : Offer) : Prop :=
  (∀ n : ℕ, n ≤ 16 → ∃ t, paid C hr x (path u w n) t ∧ t.1 = s.1) ∧
  (∀ n : ℕ, n ≤ 12 → remaining C x (path u w (n+4)) = remaining C x (path u w n)) ∧
  remaining C x (path u w 2) ≠ remaining C x (path u w 0)

def partialGraph (C : NNReal) (hr : Respects C) (x s : Room) (u : Offer) (a d : Pattern) : Prop :=
  ∃ (v : Offer) (t y : Room),
    paid C hr x v t ∧ t.1 = s.1 ∧ patternOf t = a ∧
    paid C hr x (v.append u) y ∧ y.1 = s.1 ∧ patternOf y = d

variable {F : Receiver} {u : Offer}

def seenHere (C : NNReal) (hr : Respects C) (x : Room) (s : Room) (w u : Offer)
    (a d : Pattern) : Prop :=
  ∃ (v : Offer) (t y : Room), starts (v.append u) (path u w 16) ∧
    paid C hr x v t ∧ t.1 = s.1 ∧ patternOf t = a ∧
    paid C hr x (v.append u) y ∧ y.1 = s.1 ∧ patternOf y = d

end Seeker.Audit236
