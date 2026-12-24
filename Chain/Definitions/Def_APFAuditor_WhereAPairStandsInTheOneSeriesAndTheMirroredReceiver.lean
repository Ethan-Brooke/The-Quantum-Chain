/-
name: APFAuditor_WhereAPairStandsInTheOneSeriesAndTheMirroredReceiver
title: Where a pair stands in the one series, and the mirrored receiver
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 236, 21 December 2026, Closet auditor/236; research, carried under record 196. Definitions are placed apart from theorems. One proof step is done by counting, in place of a raised limit. No statement is changed.
status: definitions only.
statement: in words.
 occurs: a pair stands at a cut of the one word and is answered there as it is alone. opposite, direct: the receiver of the difference and the ordinary one.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_OneFixedSeriesOfSixteenUsesFromRestAndWhatIsAskedAtItsCuts
import Theorems.Thm_APFAuditor_one_fixed_series_of_sixteen_uses_from_rest_passes_exactly_when_it_repeats_every_four_cuts_and_not_every_two_and_it_visits_all_sixteen_pairs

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

open Seeker.Fifth321 (oldBit)

variable {F : Receiver}

def occurs (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room)
    (F : Receiver) (a : Pattern) : Prop :=
  ∃ (v : Offer) (t y : Room),
    let r := v.append (wireAt (Wire336.draw F))
    starts r (series F w rest tape) ∧
    paid C hr x v t ∧ t.1 = s.1 ∧ patternOf t = a ∧
    paid C hr x r y ∧ y.1 = s.1 ∧ patternOf y = F a ∧
    remaining C x r = remaining C x (delivery F w a)

/-- A single fixed left-reflecting wire. Even the halfway cuts agree. -/
def opposite (z : Pattern) : Pattern := (base,phase (z.1.swap,z.2))

def direct := Answer336.output Extra336.clear

end Seeker.Audit236
