/-
name: APFAuditor_AnAnswerOnSixteenSettingsThatCanBeUsedAgain
title: An answer on sixteen settings that can be used again
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 240, 21 December 2026, Closet auditor/240, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 stable: equal answers stay equal after the same move. total: the classes of the product. bumped: the table of the control. later: one word that does a move after the answer, in paid futures.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_S342_TheContactThatPassesAWaitingChangeToTheOtherDrive
import Theorems.Thm_APFSeeker_one_crossing_at_a_settled_modulator_is_one_forward_quarter_turn_and_one_fixed_wire_gives_it_to_both_rings_from_either_side

set_option autoImplicit false

namespace Seeker.Fold240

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

open Cycle326 Contact326 Whole335 Actual335

open Pair339 Moves339 Flag321

open Moments340 Spread340 Clock341

open APFPaper5.K1

open Trace341 (visited)

open Flow342 (give)

variable {Y : Type*} {R : Pattern → Y}

/-- Each input is allowed to act differently. Only equality preservation. -/
def stable (R : Pattern → Y) (T : Pattern → Pattern) : Prop :=
  ∀ p r, R p = R r → R (T p) = R (T r)

def total (R : Pattern → Y) : Prop :=
  ∀ p r, R p = R r ↔ productReading (array p) = productReading (array r)

/-- Complete exchange invariance, a four-valued answer and a live half-turn
    do not by themselves imply the product classes. -/
def bumped (p : Pattern) : Signs :=
  let z := (quiet ∘ reverseRight) p
  if p.1 = p.2 then spin z else z

/-- One physical continuation for a port, with full spent history.
    Each step must itself run and return to its row up to paid futures. -/
def later (C : NNReal) (hr : Respects C) (x : Room) (V : Family) (T : Pattern → Pattern) :=
  ∃ d : Offer, ∀ p, (∃ y, paid C hr x ((V p).append d) y) ∧
    remaining C x ((V p).append d) = response C x V (T p)

end Seeker.Fold240
