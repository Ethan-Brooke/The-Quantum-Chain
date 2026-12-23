/-
name: APFSeeker_S340_TwoCommandsWithoutAResetAndTheSignsTheyReturn
title: Two commands without a reset, and the signs they return
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 340 of the packet 350 to 353 (251 sources), Closet seeker/340/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 The definitions of trial 340, each under the author's own name and, where there is one, the author's own comment: Spread340.stable,
    Spread340.exactClasses, Cancel340.checkSwap, Panel340.report, Panel340.screened, Moments340.member, Moments340.num, Moments340.linked,
    Result340.test, Result340.trial.
 Sources, in order: Spread340, Cancel340, Panel340, Moments340, Result340.
note: The original two-ring occupant and its alignment are used throughout. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S339_TheMovesOfTheAnswerThatCarryATurnOfEachMember
import Definitions.Def_APFSeeker_S320_TheEightRawJointsPackedInTwoHeldRingsAndTheFifthPreparation
import Definitions.Def_APFSeeker_S335_TheSixReturnChecksTheSixteenOrderedPairsAndTheWordThatMeetsThem
import Definitions.Def_APFSeeker_S321_TheFourReferencesTheCancellationPanelAndTheAnswersOfOneHeldPair
import Definitions.Def_APFSeeker_S326_AReturnedAnswerHandedBackAtEitherPlaceAndTheTwoContacts
import Definitions.Def_APFSeeker_S319_TheWiresThatWriteTheProductOrTheConjugateBeforeTheCopyAndTheRenewedService
import Theorems.Thm_APFSeeker_a_detectable_simultaneous_turn_and_any_loss_force_both_the_product_and_the_shared_turn
import Theorems.Thm_APFSeeker_a_loss_and_two_surviving_distinctions_force_the_product_even_for_arbitrary_answers
import Theorems.Thm_APFSeeker_each_step_of_the_mark_meeting_preserves_the_carried_task_and_the_complete_three_key_bill
import Theorems.Thm_APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading
import Theorems.Thm_APFSeeker_the_eight_paid_histories_obey_the_knock_condition_for_every_choice_of_the_last_wire

set_option autoImplicit false

namespace Seeker.Actual335
end Seeker.Actual335
namespace Astra.Apparatus316
end Astra.Apparatus316
namespace Astra.RecordRefinement316
end Astra.RecordRefinement316
namespace Seeker.Cancel340
end Seeker.Cancel340
namespace Seeker.Contact326
end Seeker.Contact326
namespace Seeker.Cut339
end Seeker.Cut339
namespace Seeker.Cycle326
end Seeker.Cycle326
namespace Seeker.Flag321
end Seeker.Flag321
namespace Seeker.Moments340
end Seeker.Moments340
namespace Seeker.Moves339
end Seeker.Moves339
namespace Seeker.Pair339
end Seeker.Pair339
namespace Seeker.Panel321
end Seeker.Panel321
namespace Seeker.Panel340
end Seeker.Panel340
namespace Seeker.Cancel321
end Seeker.Cancel321
namespace Seeker.Duty321
end Seeker.Duty321
namespace Seeker.Effects321
end Seeker.Effects321
namespace Seeker.Fifth321
end Seeker.Fifth321
namespace Seeker.Other319
end Seeker.Other319
namespace Seeker.Pack320
end Seeker.Pack320
namespace Seeker.Serial319
end Seeker.Serial319
namespace Seeker.Trial320
end Seeker.Trial320
namespace Seeker.Spread340
end Seeker.Spread340
namespace Seeker.Whole335
end Seeker.Whole335

namespace Seeker.Spread340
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

/-- Only equality of answers has to survive a further input move.
    The output need not have a specified number, size or action. -/
def stable {Y : Type*} (R : Pattern → Y) : Prop :=
  ∀ a b, R a = R b → R (left a) = R (left b) ∧ R (right a) = R (right b)

variable {Y : Type*} {R : Pattern → Y}

def exactClasses (R : Pattern → Y) : Prop :=
  ∀ a b, R a = R b ↔ productReading (array a) = productReading (array b)

end Seeker.Spread340

namespace Seeker.Cancel340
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
open Panel321 Spread340 Cut339
variable {V : Family} {u : Pattern → Room}

/-- Only these two actual inputs are compared under exchange. -/
def checkSwap (C : NNReal) (x : Room) (V : Family) : Prop :=
  remaining C x ((V (left home)).append Frame194.exchangeWord) = response C x V (right home)

end Seeker.Cancel340

namespace Seeker.Panel340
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
open Panel321 Cut339

def report (c : Bool) (a : Pattern) : Signs :=
  if c then base else if (a.1.1 != a.1.2) = (a.2.1 != a.2.2) then base else Cycle326.two

/-- Leaving the signs in place preserves all four answers even
    after the cancellation mark itself has been read. -/
def screened (c : Bool) (w : Offer) (a : Pattern) :=
  (setting true (issued c w a)).append (readFlag (report c a))

end Seeker.Panel340

namespace Seeker.Moments340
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
open Cut339

def member (l : Bool) : Op := if l then .first else .second

def num (z : Room) := component (patternOf z).2

def linked (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room)
    (c i j : Bool) (a : Pattern) : Prop :=
  let v := issued c w a
  let l := afterOp c (member i) v
  let r := afterOp c (member j) l
  let a' := move (member i) a
  let a'' := move (member j) a'
  ∃ t y, paid C hr x v (answer c s a) ∧ paid C hr x l t ∧ paid C hr x r y ∧
    remaining C x l = response C x (issued c w) a' ∧
    remaining C x r = response C x (issued c w) a'' ∧
    (num (answer c s a) + num y = 0 ↔ i = j ∨ c = true) ∧
    (i ≠ j → c = false → remaining C x r = remaining C x v)

end Seeker.Moments340

namespace Seeker.Result340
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
open Cut339 Cancel340 Spread340 Panel340 Moments340
open Seeker.Fifth321 (oldBit)

/-- The same existing address 17 reads the sign expected of a
    reversal from idle. It is never a negative-outcome detector. -/
def test (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room)
    (c i j : Bool) : Prop :=
  let v := issued c w home
  let l := afterOp c (member i) v
  let r := afterOp c (member j) l
  ∃ t y, paid C hr x v (answer c s home) ∧ paid C hr x l t ∧ paid C hr x r y ∧
    (num (answer c s home) + num y = 0 ↔ i = j ∨ c = true) ∧
    (remaining C x r ⟨gTwo,oldBit⟩ ↔ num (answer c s home) + num y = 0) ∧
    ((i = j ∨ c = true) → paid C hr x (r.append oldBit) y) ∧
    (i ≠ j → c = false → remaining C x r = remaining C x v)

def trial (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room) : Prop :=
  Result339.trial C hr x w s ∧
  ∀ c : Bool,
    (checkSwap C x (issued c w) ∧ stable (response C x (issued c w)) ∧
      response C x (issued c w) (right (right home)) ≠ response C x (issued c w) home) ∧
    (let v := issued c w (left home)
     let y := answer c s (left home)
     (exactClasses (response C x (issued c w)) ↔ Persistence307.paid C hr x
       ((Flag321.setting true v).append (readFlag base)) (marked true y)) ∧
     (exactClasses (response C x (issued c w)) ↔ c = true)) ∧
    (let v := issued c w (left home)
     let y := answer c s (left home)
     chance y (screen (answer true s home)) = (if c then 0 else 1) ∧
     (Panel321.flags C x v true base ↔ c = true) ∧
     (remaining C x v ⟨gTwo,detector home⟩ ↔ c = false) ∧
     (c = true → Persistence307.paid C hr x
       ((Flag321.setting true v).append (readFlag base)) (marked true y)) ∧
     (c = false → Persistence307.paid C hr x (v.append (detector home)) (detected home y))) ∧
    (∀ a, chance (answer c s a) (screen (answer true s home)) =
      if report c a = base then 0 else 1) ∧
    (∀ a k, let v := issued c w a
            let y := answer c s a
            Persistence307.paid C hr x (Flag321.setting k v) (marked k y) ∧
            (∀ r, Panel321.flags C x v k r ↔ r = report c a) ∧
            Persistence307.paid C hr x ((Flag321.setting k v).append (readFlag (report c a))) (marked k y) ∧
            component (report c a) * component (patternOf y).2 -
              component base * component (patternOf y).1 = 0) ∧
    (∀ a d, (equalEffects (answer c s a) (answer c s d) ↔ report c a = report c d) ∧
      (remaining C x (Flag321.setting false (issued c w a)) =
        remaining C x (Flag321.setting false (issued c w d)) ↔ report c a = report c d)) ∧
    (∀ a d, remaining C x (screened c w a) = remaining C x (screened c w d) ↔
      panelCode c a = panelCode c d) ∧
    (∀ i j a, linked C hr x w s c i j a) ∧ ∀ i j, test C hr x w s c i j

end Seeker.Result340
