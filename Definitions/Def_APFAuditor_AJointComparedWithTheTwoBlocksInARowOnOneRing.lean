/-
name: APFAuditor_AJointComparedWithTheTwoBlocksInARowOnOneRing
title: A joint compared with the two blocks in a row on one ring
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 237, 21 December 2026, Closet auditor/237, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 testWord: a use after a knock setting. exactPaid: two inputs have the same paid futures exactly for one product. lineMatch, lineInterface: one change makes the joint's futures those of the two blocks in a row; and it can be undone.
 feedback: the joint passes the series after one change.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AContinuationThatRunsAtEverySettledCutItsTableItsUndoingAndTheTwoBlocksInARow
import Theorems.Thm_APFAuditor_every_fixed_continuation_on_the_settled_grid_acts_by_a_table_a_renaming_can_be_undone_in_every_paid_future_and_two_blocks_can_be_run_in_a_row_on_one_ring

set_option autoImplicit false

namespace Seeker.Audit237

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

open Audit236

variable {u : Offer} {F : Receiver}

def testWord (u v : Offer) (m : Signs) : Offer := (Feed335.setup false m v).append u

def exactPaid (C : NNReal) (x : Room) (w u : Offer) :=
  ∀ a b, remaining C x (together w u a) = remaining C x (together w u b) ↔
    productReading (array a) = productReading (array b)

/-- Read the SAME two lists of ordinary knock commands. Once on separate
    rings followed by the receiver, once in succession on ring one. -/
def lineMatch (C : NNReal) (x : Room) (w u : Offer) (A : Label) :=
  ∀ a, remaining C x ((together w u a).append (physical A)) = remaining C x (line w a)

def lineInterface (C : NNReal) (hr : Respects C) (x s : Room) (w u : Offer) :=
  ∃ A : Label, undo C hr x s (physical A) (physical A.symm) ∧
    undo C hr x s (physical A.symm) (physical A) ∧ lineMatch C x w u A

def feedback (C : NNReal) (hr : Respects C) (x s : Room) (w u : Offer) :=
  ∃ A : Label, fourProbeTest C hr x w s (u.append (physical A))

end Seeker.Audit237
