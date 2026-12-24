/-
name: APFAuditor_AWordFromTheJointToTheTwoBlocksInARowAndAWordBack
title: A word from the joint to the two blocks in a row, and a word back
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 237, 21 December 2026, Closet auditor/237, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 presents, returns: one fixed word leads there, or back, on every input, with every paid future the same. extraBit, blank: a joint that keeps one more bit, and one that keeps nothing.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AJointComparedWithTheTwoBlocksInARowOnOneRing
import Theorems.Thm_APFAuditor_a_joint_has_the_classes_of_the_product_exactly_when_one_reversible_change_after_it_gives_the_two_blocks_in_a_row_and_exactly_when_it_passes_after_one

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

def presents (C : NNReal) (hr : Respects C) (x s : Room) (w u : Offer) :=
  ∃ d : Offer, ∀ a, (∃ y, paid C hr x ((together w u a).append d) y ∧ y.1 = s.1) ∧
    remaining C x ((together w u a).append d) = remaining C x (line w a)

def returns (C : NNReal) (hr : Respects C) (x s : Room) (w u : Offer) :=
  ∃ d : Offer, ∀ a, (∃ y, paid C hr x ((line w a).append d) y ∧ y.1 = s.1) ∧
    remaining C x ((line w a).append d) = remaining C x (together w u a)

def extraBit := Answer336.output Extra336.extra

def blank (_ : Pattern) := rest

end Seeker.Audit237
