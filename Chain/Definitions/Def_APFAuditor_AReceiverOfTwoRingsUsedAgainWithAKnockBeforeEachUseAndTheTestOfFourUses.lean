/-
name: APFAuditor_AReceiverOfTwoRingsUsedAgainWithAKnockBeforeEachUseAndTheTestOfFourUses
title: A receiver of two rings used again with a knock before each use, and the test of four uses
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 236, 21 December 2026, Closet auditor/236; research, carried under record 196. Definitions are placed apart from theorems. One proof step is done by counting, in place of a raised limit. No statement is changed.
status: definitions only.
statement: in words.
 offerAt: one knock, or five, shared between the two rings in one of four ways. Receiver, nextAt, tail3: a table, one use of it after a knock, and three. passes: back after four uses whatever the first knock, and somewhere not back
 after two. phase: the sum of the two settings.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_S336_ThreeReceiversWithOneAnswerAndDifferentSpareSigns
import Theorems.Thm_APFSeeker_the_whole_bill_does_not_choose_between_three_receivers_that_give_the_same_signed_answer_and_keep_four_eight_or_sixteen_paid_futures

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

/-- One ordinary knock, or five, redistributed before the same contact. -/
def offerAt (m : Signs) (z : Pattern) : Pattern :=
  (spin^[Six335.count m] z.1, spin^[Six335.extra m] z.2)

abbrev Receiver := Pattern → Pattern

def nextAt (F : Receiver) (m : Signs) (z : Pattern) := F (offerAt m z)

def tail3 (F : Receiver) (z : Pattern) :=
  nextAt F base (nextAt F base (nextAt F base z))

/-- Neither the product, a decoder, a blank ring nor a hand occurs here. -/
def passes (F : Receiver) : Prop :=
  (∀ a m, tail3 F (nextAt F m (F a)) = F a) ∧
  ∃ a, nextAt F base (nextAt F base (F a)) ≠ F a

def phase (z : Pattern) := (quiet ∘ reverseRight) z

variable {F : Receiver}

end Seeker.Audit236
