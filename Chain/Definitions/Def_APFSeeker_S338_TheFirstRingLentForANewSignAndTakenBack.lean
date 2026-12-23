/-
name: APFSeeker_S338_TheFirstRingLentForANewSignAndTakenBack
title: The first ring lent for a new sign and taken back
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 338 of the packet 350 to 353 (251 sources), Closet seeker/338/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 The definitions of trial 338, each under the author's own name and, where there is one, the author's own comment: Fix338.fixedAt,
    Use338.write, Use338.put, Use338.putRoom, Use338.restore, Use338.takeBack, Use338.backRoom, Space338.fits, Restore338.restorable,
    Loan338.lend, Result338.trial.
 Sources, in order: Fix338, Use338, Space338, Restore338, Loan338, Result338.
note: The original two-ring occupant and its alignment are used throughout. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S337_TheWaysHeldByEachRingOfTheThreeReceivers
import Definitions.Def_APFSeeker_S336_ThreeReceiversWithOneAnswerAndDifferentSpareSigns
import Definitions.Def_APFSeeker_S335_TheSixReturnChecksTheSixteenOrderedPairsAndTheWordThatMeetsThem
import Definitions.Def_APFSeeker_S321_TheFourReferencesTheCancellationPanelAndTheAnswersOfOneHeldPair
import Definitions.Def_APFSeeker_S320_TheEightRawJointsPackedInTwoHeldRingsAndTheFifthPreparation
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
namespace Seeker.Answer336
end Seeker.Answer336
namespace Seeker.Apply338
end Seeker.Apply338
namespace Astra.Apparatus316
end Astra.Apparatus316
namespace Astra.RecordRefinement316
end Astra.RecordRefinement316
namespace Seeker.Contact326
end Seeker.Contact326
namespace Seeker.Cycle326
end Seeker.Cycle326
namespace Seeker.Extra336
end Seeker.Extra336
namespace Seeker.Fix338
end Seeker.Fix338
namespace Seeker.Loan338
end Seeker.Loan338
namespace Seeker.Restore338
end Seeker.Restore338
namespace Seeker.Cancel321
end Seeker.Cancel321
namespace Seeker.Duty321
end Seeker.Duty321
namespace Seeker.Effects321
end Seeker.Effects321
namespace Seeker.Other319
end Seeker.Other319
namespace Seeker.Pack320
end Seeker.Pack320
namespace Seeker.Serial319
end Seeker.Serial319
namespace Seeker.Trial320
end Seeker.Trial320
namespace Seeker.Space338
end Seeker.Space338
namespace Seeker.Use338
end Seeker.Use338
namespace Seeker.Whole335
end Seeker.Whole335

namespace Seeker.Fix338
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
open Whole335 Actual335 Contact326 Answer336 Extra336

/-- Even allowing every designated distinction, rather than only
    the three paid ones, do the records fix the entire first held state? -/
def fixedAt (r : Pattern → Room) : Prop :=
  ∀ a b, (∀ D : APFOne.Dist gTwo, D.val (r a) = D.val (r b)) →
    context89 (r a).2 0 = context89 (r b).2 0

end Seeker.Fix338

namespace Seeker.Use338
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
open Cycle326 Whole335 Actual335 Contact326 Answer336 Extra336

/-- A single new four-valued setting in the first ring. The operation
    does not inspect which history brought the previous answer. -/
def write (k : Signs) (z : Pattern) : Pattern := (k,z.2)

def put (k : Signs) := wireAt (Wire336.draw (write k))

def putRoom (k : Signs) (s : Room) := Wire336.out (write k) s

def restore (h : Signs → Signs) (z : Pattern) : Pattern := (h z.2,z.2)

def takeBack (h : Signs → Signs) := wireAt (Wire336.draw (restore h))

def backRoom (h : Signs → Signs) (s : Room) := Wire336.out (restore h) s

end Seeker.Use338

namespace Seeker.Space338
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
open Whole335 Actual335 Contact326 Answer336 Extra336

/-- Store an independent sign alongside the complete former paid
    future. Each of the sixteen input preparations and each fresh sign
    must be served. The two held rings can be encoded in any fashion.
    Even the continuation word is allowed to depend on both inputs.
    The grid and book at delivery are common. -/
def fits (C : NNReal) (hr : Respects C) (x : Room) (v : Family) : Prop :=
  ∃ (Un : Pattern → Signs → Offer) (r : Pattern → Signs → Room),
    (∀ a k, paid C hr x ((v a).append (Un a k)) (r a k)) ∧
    (∀ a k d j, (r a k).1 = (r d j).1) ∧
    ∀ a k d j, remaining C x ((v a).append (Un a k)) =
      remaining C x ((v d).append (Un d j)) →
      k = j ∧ response C x v a = response C x v d

end Seeker.Space338

namespace Seeker.Restore338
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
open Whole335 Actual335 Contact326 Answer336 Extra336
open Space338 Use338
variable {V : Family} {r : Pattern → Room}

/-- Recoverability by the very same final native word, including
    the price of both the new command and the restoration. -/
def restorable (C : NNReal) (hr : Respects C) (x : Room) (V : Family)
    (r : Pattern → Room) : Prop :=
  ∃ h : Signs → Signs, ∀ a k,
    let v := (V a).append (put k)
    let y := putRoom k (r a)
    let u := v.append (takeBack h)
    paid C hr x v y ∧ y.1 = (r a).1 ∧ patternOf y = (k,signAt (r a) 1) ∧
    paid C hr x u (backRoom h y) ∧ remaining C x u = remaining C x (V a)

end Seeker.Restore338

namespace Seeker.Loan338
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
open Whole335 Actual335 Contact326 Answer336 Extra336
open Space338

/-- One fixed preparation of the known start, followed by a single
    fixed restoration. No joint formula and no grid assumption on the
    intermediate room. Both words must actually run on every input. -/
def lend (C : NNReal) (hr : Respects C) (x : Room) (V : Family) : Prop :=
  ∃ L R : Offer, ∀ a, ∃ y z : Room,
    paid C hr x ((V a).append L) y ∧ signAt y 0 = base ∧
    paid C hr x (((V a).append L).append R) z ∧
    remaining C x (((V a).append L).append R) = response C x V a

variable {V : Family} {r : Pattern → Room}

end Seeker.Loan338

namespace Seeker.Result338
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
open Whole335 Actual335 Contact326 Answer336 Extra336
open Apply338 Loan338 Fix338 Restore338

def trial (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room) : Prop :=
  Price337.comparison C hr x w s ∧
  (∀ c : Bool, fixedAt (Actual335.finalRoom s c) ∧ lend C hr x (Actual335.store w c) ∧
    Space338.fits C hr x (Actual335.store w c) ∧
    (capable C hr x (Actual335.store w c) ↔ c = true) ∧
    (response C x (Actual335.store w c) (Cycle326.one,base) =
      response C x (Actual335.store w c) (base,Cycle326.one) ↔ c = true)) ∧
  (∀ (c : Bool) (a : Pattern) (k : Signs),
    let v := Actual335.store w c a
    let y := Actual335.finalRoom s c a
    let u := turnsOf (Six335.count k) v
    let z := moved (Six335.count k) y
    paid C hr x v y ∧ paid C hr x u z ∧ z.1 = s.1 ∧ patternOf z = (k,panelCode c a) ∧
    paid C hr x (u.append Resume336.clean) (Wire336.out Resume336.reset z) ∧
    remaining C x (u.append Resume336.clean) = remaining C x v) ∧
  (∀ u, (fixedAt (rooms s u) ↔ ∀ a d, u a = u d) ∧
    capable C hr x (words w u) ∧
    (lend C hr x (words w u) ↔ Space338.fits C hr x (words w u)) ∧
    (lend C hr x (words w u) ↔ restorable C hr x (words w u) (rooms s u)) ∧
    (lend C hr x (words w u) ↔
      ∀ a d, panelCode true a = panelCode true d → u a = u d) ∧
    (lend C hr x (words w u) ↔
      ∀ a d, response C x (words w u) a = response C x (words w u) d ↔
        productReading (array a) = productReading (array d))) ∧
  (¬ fixedAt (rooms s (panelCode true)) ∧ lend C hr x (words w (panelCode true))) ∧
  lend C hr x (words w clear) ∧ ¬ lend C hr x (words w Extra336.extra) ∧
    ¬ lend C hr x (words w Prod.fst)

end Seeker.Result338
