/-
name: APFAuditor_OneFixedSeriesOfSixteenUsesFromRestAndWhatIsAskedAtItsCuts
title: One fixed series of sixteen uses from rest, and what is asked at its cuts
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 236, 21 December 2026, Closet auditor/236; research, carried under record 196. Definitions are placed apart from theorems. One proof step is done by counting, in place of a raised limit. No statement is changed.
status: definitions only.
statement: in words.
 tape: the sixteen knock settings, each of four four times over. cut: the settings after so many uses. clocked: back after four cuts and not after two. oneRun: the same in paid futures.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_TheRestingPairASeriesOfFourUnevenUsesAndAReceiverSplitOverTwoRings
import Theorems.Thm_APFAuditor_the_whole_answer_can_be_split_over_two_rings_and_a_receiver_that_shows_the_right_ring_but_keeps_more_is_caught_by_its_next_use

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

variable {F : Receiver}

local notation "B" => Cycle326.one

local notation "T" => Cycle326.two

local notation "D" => Cycle326.three

def tape : List Signs := [base,base,base,base,B,B,B,B,T,T,T,T,D,D,D,D]

def cut (F : Receiver) (n : ℕ) := traceAt F rest (tape.take n)

def clocked (F : Receiver) :=
  (∀ n : ℕ, n ≤ 12 → cut F (n+4) = cut F n) ∧ cut F 2 ≠ cut F 0

def oneRun (C : NNReal) (x : Room) (w : Offer) (F : Receiver) : Prop :=
  let view := fun n : ℕ => remaining C x (series F w rest (tape.take n))
  (∀ n : ℕ, n ≤ 12 → view (n+4) = view n) ∧ view 2 ≠ view 0

open Inside335

end Seeker.Audit236
