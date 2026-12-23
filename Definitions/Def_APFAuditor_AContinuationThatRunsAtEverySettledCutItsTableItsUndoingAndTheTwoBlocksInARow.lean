/-
name: APFAuditor_AContinuationThatRunsAtEverySettledCutItsTableItsUndoingAndTheTwoBlocksInARow
title: A continuation that runs at every settled cut, its table, its undoing, and the two blocks in a row
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 237, 21 December 2026, Closet auditor/237, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 ready, acts: a word that runs at every settled cut, and the table it acts by. undo: a word taken back by another, in paid futures. line: both blocks of knocks in a row on one ring. together: each member's knocks on its own ring, and
 then the joint.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AReversibleRenamingOfSettingsTheRowWithTheFirstAtRestAndExactClasses
import Definitions.Def_APFAuditor_TheRenamingSetFromTheFourAnswersOnTheRowWithTheFirstAtRest
import Theorems.Thm_APFAuditor_two_inputs_with_one_product_are_two_with_one_sum_and_any_finite_part_of_a_faithful_row_can_be_renamed_to_the_second_ring_alone
import Theorems.Thm_APFAuditor_a_receiver_has_the_classes_of_the_product_exactly_when_after_one_reversible_renaming_set_on_four_answers_it_passes_the_one_series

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

open Actual335

variable {u d : Offer} {F G : Receiver}

/-- Totality only on the fixed paid grid and the settled two-ring cuts. -/
def ready (C : NNReal) (hr : Respects C) (x s : Room) (u : Offer) :=
  ∀ {v : Offer} {t : Room}, paid C hr x v t → t.1 = s.1 →
    ∃ y, paid C hr x (v.append u) y ∧ y.1 = s.1

def acts (C : NNReal) (hr : Respects C) (x s : Room) (u : Offer) (F : Receiver) :=
  ∀ {v : Offer} {t : Room}, paid C hr x v t → t.1 = s.1 →
    ∃ y, paid C hr x (v.append u) y ∧ y.1 = s.1 ∧ patternOf y = F (patternOf t)

/-- Reversal at the level of all admitted future words. No claim of a
    raw syntax inverse, a zero-key interval or an R193 hold is needed. -/
def undo (C : NNReal) (hr : Respects C) (x s : Room) (u d : Offer) :=
  ∀ {v : Offer} {t : Room}, paid C hr x v t → t.1 = s.1 →
    (∃ y, paid C hr x (v.append u) y ∧ y.1 = s.1) ∧
    (∃ z, paid C hr x ((v.append u).append d) z ∧ z.1 = s.1 ∧ patternOf z = patternOf t) ∧
    remaining C x ((v.append u).append d) = remaining C x v

/-- No joint code. Issue both blocks of ordinary commands, in order, on ring 1. -/
def line (w : Offer) (a : Pattern) :=
  Run326.straight (Six335.count a.2) (Run326.straight (Six335.count a.1) w)

def together (w u : Offer) (a : Pattern) := (prep w a).append u

end Seeker.Audit237
