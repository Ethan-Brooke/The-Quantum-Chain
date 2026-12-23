/-
name: APFAuditor_TheRestingPairASeriesOfFourUnevenUsesAndAReceiverSplitOverTwoRings
title: The resting pair, a series of four uneven uses, and a receiver split over two rings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 236, 21 December 2026, Closet auditor/236; research, carried under record 196. Definitions are placed apart from theorems. One proof step is done by counting, in place of a raised limit. No statement is changed.
status: definitions only.
statement: in words.
 rest, uneven: the resting pair, and one uneven series. splitCode, splitWire: the high and the low half of the sum on different rings. richer: what the question shows of a receiver that keeps too much.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AReadingSetOnTheRowWithTheFirstMemberAtRestAndTheReceiverThatAnswersOnTheFirstRing
import Theorems.Thm_APFAuditor_once_the_row_with_the_first_member_at_rest_is_read_every_pair_is_read_and_there_is_one_reading_of_sums_with_exactly_the_kernel_of_the_product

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

open Answer336 Extra336

open Seeker.Fifth321 (oldBit)

def rest : Pattern := (base,base)

def uneven : List Signs := [Cycle326.one,base,base,base]

/-- Both held rings carry information. Neither sign alone has four values. -/
def splitCode (k : Signs) : Pattern := ((k.2,k.2),(k.1 != k.2,false))

def splitWire (a : Pattern) := splitCode (phase a)

def richer (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room)
    (F : Receiver) : Prop :=
  ¬ test C x w F ∧
  ¬ remaining C x (delivery F w rest) ⟨gTwo,oldBit⟩ ∧
  remaining C x (series F w rest uneven) ⟨gTwo,oldBit⟩ ∧
  paid C hr x ((series F w rest uneven).append oldBit) (endRoom F s rest uneven)

end Seeker.Audit236
