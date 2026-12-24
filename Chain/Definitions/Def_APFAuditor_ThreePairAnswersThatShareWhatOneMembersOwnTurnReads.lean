/-
name: APFAuditor_ThreePairAnswersThatShareWhatOneMembersOwnTurnReads
title: Three pair answers that share what one member's own turn reads
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 241, 21 December 2026, Closet auditor/241, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 seams: the three agreements. reflectedTests: what a mirrored answer identifies and tells apart. noJoin: no faithful renaming makes three of them agree. check: the statement on the original trial.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_S343_TheUpdatesARingNeedsBetweenTwoSettledAnswers_part_1
import Definitions.Def_APFSeeker_S343_TheUpdatesARingNeedsBetweenTwoSettledAnswers_part_2
import Theorems.Thm_APFSeeker_an_answer_of_two_held_rings_that_settles_by_five_updates_and_loses_one_distinction_has_just_the_product_classes_and_six_updates_allow_the_reflected_part_1
import Theorems.Thm_APFSeeker_an_answer_of_two_held_rings_that_settles_by_five_updates_and_loses_one_distinction_has_just_the_product_classes_and_six_updates_allow_the_reflected_part_2

set_option autoImplicit false

namespace Seeker.Join241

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

open Deadline343 Receiver343 Loss343 Trials343

open Cut339

open Result343 (sameAnswers achieved)

variable {Y : Type*}

/-- Three pair tables AB, BC and CA. Only three overlaps are used, each
    with one member alone and the other member at its reference setting. -/
def seams (AB BC CA : Pattern → Y) : Prop :=
  AB (base,three) = BC (three,base) ∧
  BC (base,one) = CA (one,base) ∧
  CA (base,three) = AB (three,base)

def reflectedTests (Q : Pattern → Y) : Prop :=
  Q (one,base) = Q (base,three) ∧ Q (three,base) = Q (base,one) ∧
  Q (one,base) ≠ Q (three,base)

/-- Even unrelated injective codings into a common comparison type fail. -/
def noJoin (R : Pattern → Y) :=
  ∀ {Z : Type} (A B D : Y → Z), Function.Injective A → Function.Injective B →
    Function.Injective D → ¬seams (A ∘ R) (B ∘ R) (D ∘ R)

/-- Separate, physically admitted pair trials. The comparison of their
    classes is a mathematical test, with no new step, third owner or bill. -/
def check (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room) :=
  let R := response C x (issued true w)
  (∀ c z, paid C hr x (issued c w z) (answer c s z)) ∧
  seams R R R ∧ R (one,base) ≠ R (three,base) ∧
  noJoin (response C x (issued false w)) ∧
  achieved C hr x (Six343.recorded w) (Six343.output s) 6 ∧
  noJoin (response C x (Six343.recorded w))

end Seeker.Join241
