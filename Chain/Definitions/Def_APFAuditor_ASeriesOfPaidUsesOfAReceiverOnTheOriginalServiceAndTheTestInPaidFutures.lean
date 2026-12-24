/-
name: APFAuditor_ASeriesOfPaidUsesOfAReceiverOnTheOriginalServiceAndTheTestInPaidFutures
title: A series of paid uses of a receiver on the original service, and the test in paid futures
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 236, 21 December 2026, Closet auditor/236; research, carried under record 196. Definitions are placed apart from theorems. One proof step is done by counting, in place of a raised limit. No statement is changed.
status: definitions only.
statement: in words.
 delivery, advance, series: the first use and those after it, as words. arrived, reached, endRoom: the rooms they reach. traceAt: the settings by the table. test: back after four and not after two, in paid futures.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AReceiverOfTwoRingsUsedAgainWithAKnockBeforeEachUseAndTheTestOfFourUses
import Theorems.Thm_APFAuditor_a_receiver_that_comes_back_after_four_uses_with_any_knock_first_and_not_after_two_tells_two_pairs_apart_exactly_when_their_products_differ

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

open Actual335

def delivery (F : Receiver) (w : Offer) (a : Pattern) :=
  (prep w a).append (wireAt (Wire336.draw F))

def arrived (F : Receiver) (s : Room) (a : Pattern) :=
  Wire336.out F (initial s a)

def advance (F : Receiver) (w : Offer) (m : Signs) :=
  (Feed335.setup false m w).append (wireAt (Wire336.draw F))

def reached (F : Receiver) (s : Room) (m : Signs) :=
  Wire336.out F (Feed335.loaded false m s)

def series (F : Receiver) (w : Offer) (a : Pattern) (ms : List Signs) :=
  ms.foldl (advance F) (delivery F w a)

def endRoom (F : Receiver) (s : Room) (a : Pattern) (ms : List Signs) :=
  ms.foldl (reached F) (arrived F s a)

def traceAt (F : Receiver) (a : Pattern) (ms : List Signs) :=
  ms.foldl (fun z m => nextAt F m z) (F a)

def test (C : NNReal) (x : Room) (w : Offer) (F : Receiver) : Prop :=
  (∀ a m, remaining C x (series F w a [m,base,base,base]) =
      remaining C x (delivery F w a)) ∧
  ∃ a, remaining C x (series F w a [base,base]) ≠ remaining C x (delivery F w a)

end Seeker.Audit236
