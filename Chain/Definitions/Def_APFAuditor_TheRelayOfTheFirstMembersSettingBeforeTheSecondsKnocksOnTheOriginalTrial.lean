/-
name: APFAuditor_TheRelayOfTheFirstMembersSettingBeforeTheSecondsKnocksOnTheOriginalTrial
title: The relay of the first member's setting before the second's knocks, on the original trial
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 237, 21 December 2026, Closet auditor/237, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 relay: the first's knocks, the change, and the second's knocks. rightReads: two questions on the second ring. jointAt: the classes of the product in paid futures.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AFixedRewiringPutBetweenTheTwoMembersKnocks
import Theorems.Thm_APFAuditor_if_the_first_members_knocks_are_given_then_a_fixed_rewiring_and_then_the_seconds_the_classes_of_the_product_come_out_exactly_when_the_first_reaches_the_second_ring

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

open Seeker.Fifth321 (oldBit)

open Seeker.Void318

def relay (w u : Offer) (a : Pattern) :=
  Run326.straight (Six335.count a.2) ((turnsOf (Six335.count a.1) w).append u)

def rightReads (C : NNReal) (x : Room) (a b : Offer) :=
  (lit C x a 13 ↔ lit C x b 13) ∧ (lit C x a 17 ↔ lit C x b 17)

def jointAt (C : NNReal) (x : Room) (v₀ : Pattern → Offer) :=
  ∀ a d, remaining C x (v₀ a) = remaining C x (v₀ d) ↔
    productReading (array a) = productReading (array d)

end Seeker.Audit237
