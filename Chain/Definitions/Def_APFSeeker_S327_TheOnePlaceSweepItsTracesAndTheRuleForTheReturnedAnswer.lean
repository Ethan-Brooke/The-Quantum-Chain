/-
name: APFSeeker_S327_TheOnePlaceSweepItsTracesAndTheRuleForTheReturnedAnswer
title: The one place sweep, its traces, and the rule for the returned answer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 327 of the packet 350 to 353 (251 sources), Closet seeker/327/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 The definitions of trial 327, each under the author's own name and, where there is one, the author's own comment: Trace327.four,
    Trace327.passes, Sums327.threeReads, Sums327.passesThree, Stable327.enough, Short327.key, Short327.decoder, Short327.twoCode,
    Taps327.target, Taps327.question, Taps327.answer, Bench327.useWord, Bench327.useRoom, Bench327.checkedWord, Bench327.first,
    Bench327.second, Bench327.third, Bench327.fourth, Bench327.afterTwo, Bench327.afterThree, Bench327.lastRoom, Copy327.prefixAt,
    Copy327.roomAt, Copy327.copiedWord, Copy327.copiedRoom, Copy327.future, Result327.report, Sweep327.entry, Sweep327.advance,
    Sweep327.agrees, Execute327.readBoth, Execute327.idleContact, Execute327.idleRoom, Execute327.idleCheck, Execute327.pairWord,
    Execute327.pairRoom, Execute327.script, Capacity327.supports.
 Sources, in order: Trace327, Sums327, Stable327, Short327, Taps327, Bench327, Copy327, Result327, Sweep327, Execute327, Capacity327.
note: The original two-ring occupant and its alignment are used throughout. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S326_AReturnedAnswerHandedBackAtEitherPlaceAndTheTwoContacts
import Definitions.Def_APFSeeker_S321_TheFourReferencesTheCancellationPanelAndTheAnswersOfOneHeldPair
import Definitions.Def_APFSeeker_S320_TheEightRawJointsPackedInTwoHeldRingsAndTheFifthPreparation
import Definitions.Def_APFSeeker_S316_ThreeEndingsOfAFixedFamilyAndTheExchangeAndCopyThatMergesTwoOfThem
import Definitions.Def_APFSeeker_S319_TheWiresThatWriteTheProductOrTheConjugateBeforeTheCopyAndTheRenewedService
import Theorems.Thm_APFSeeker_a_detectable_simultaneous_turn_and_any_loss_force_both_the_product_and_the_shared_turn
import Theorems.Thm_APFSeeker_a_loss_and_two_surviving_distinctions_force_the_product_even_for_arbitrary_answers
import Theorems.Thm_APFSeeker_each_step_of_the_mark_meeting_preserves_the_carried_task_and_the_complete_three_key_bill
import Theorems.Thm_APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading
import Theorems.Thm_APFSeeker_the_eight_paid_histories_obey_the_knock_condition_for_every_choice_of_the_last_wire

set_option autoImplicit false

namespace Astra.Apparatus316
end Astra.Apparatus316
namespace Astra.RecordRefinement316
end Astra.RecordRefinement316
namespace Seeker.Bench327
end Seeker.Bench327
namespace Seeker.Binding326
end Seeker.Binding326
namespace Seeker.Contact326
end Seeker.Contact326
namespace Seeker.Copy327
end Seeker.Copy327
namespace Seeker.Cycle326
end Seeker.Cycle326
namespace Seeker.Run326
end Seeker.Run326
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
namespace Seeker.Sums327
end Seeker.Sums327
namespace Seeker.Sweep327
end Seeker.Sweep327
namespace Seeker.Taps327
end Seeker.Taps327
namespace Seeker.Trace327
end Seeker.Trace327

namespace Seeker.Trace327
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
open Cycle326 Binding326 Run326

/-- One uninterrupted experiment. Each result feeds the next input.
    No test asks for the other bit or for the time of a return. -/
def four (r : Index → Signs) : Prop :=
  let a := r (slot true base)
  let b := r (slot true a)
  let c := r (slot false b)
  let d := r (slot false c)
  a.2 = false ∧ b.1 = true ∧ c.2 = true ∧ d.1 = false

/-- A common returned sign can use less than the entire answer. -/
def passes {V : Type*} (R : Index → V) : Prop :=
  ∃ r : Index → Signs, (∀ i j, R i = R j → r i = r j) ∧ four r

end Seeker.Trace327

namespace Seeker.Sums327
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
open Cycle326 Trace327 Binding326

/-- Only the first three positive cell tests, with the same sign decoder
    at every step. It may forget extra detail retained by the answer. -/
def threeReads (r : Index → Signs) : Prop :=
  let a := r (slot true base)
  let b := r (slot true a)
  let c := r (slot false b)
  a.2 = false ∧ b.1 = true ∧ c.2 = true

def passesThree {V : Type*} (R : Index → V) : Prop :=
  ∃ r : Index → Signs, (∀ i j, R i = R j → r i = r j) ∧ threeReads r

end Seeker.Sums327

namespace Seeker.Stable327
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
open Cycle326 Trace327 Binding326

/-- Any stable answer which supports the four observations already
    determines the product classes. It is allowed to know more. -/
def enough {V : Type*} (R : Index → V) : Prop :=
  ∀ i j, R i = R j → productReading (point i) = productReading (point j)

end Seeker.Stable327

namespace Seeker.Short327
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
open Cycle326 Binding326 Trace327

/-- Distinct from the product: the first quotient collapses simultaneous
    turns. The second preserves only the two individual parities. -/
def key (same : Bool) (i : Index) : ℕ :=
  if same then i.1.val else 2 * (i.1.val % 2) + i.2.val

def decoder (l k : Bool) (n : ℕ) : Signs :=
  if n = key k (slot l base) then Cycle326.one else
  if n = key k togetherStep then Cycle326.two else Cycle326.three

/-- The actual plain profile, with one recoding, realizes the first
    two ordinary signs simultaneously for every choice of the two slots. -/
def twoCode (z : Signs) : Signs :=
  if z = base then Cycle326.two else Cycle326.one

end Seeker.Short327

namespace Seeker.Taps327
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
open Cycle326 Binding326 Run326

/-- Observe a single sign through one of two complementary actual cells. -/
def target (vertical yes : Bool) : Fin 18 :=
  if vertical then (if yes then 17 else 16) else (if yes then 13 else 12)

def question (vertical yes : Bool) : Offer :=
  Cells151.readCell (.inr (target vertical yes))

def answer (vertical : Bool) (a : Signs) : Bool := if vertical then a.2 else a.1

end Seeker.Taps327

namespace Seeker.Bench327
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
open Cycle326 Run326 Taps327 Binding326 Trace327

/-- False calls the ordinary native knock of the held ring. True calls
    the actual cancellation circuit, on the indicated feedback port. -/
def useWord (via l : Bool) (w : Offer) :=
  if via then leg true l w else w.append (nativeWord 1)

def useRoom (via l : Bool) (s : Room) :=
  if via then nextRoom true l s else after 1 s

def checkedWord (via l vert yes : Bool) (w : Offer) :=
  (useWord via l w).append (question vert yes)

/-- The choice of cell and of port is fixed before the run. -/
def first (v : Bool) (w : Offer) := checkedWord v true true false w

def second (v : Bool) (w : Offer) := checkedWord v true false true (first v w)

def third (v : Bool) (w : Offer) := checkedWord v false true true (second v w)

def fourth (v : Bool) (w : Offer) := checkedWord v false false false (third v w)

def afterTwo (v : Bool) (s : Room) := useRoom v true (useRoom v true s)

def afterThree (v : Bool) (s : Room) := useRoom v false (afterTwo v s)

def lastRoom (v : Bool) (s : Room) := useRoom v false (afterThree v s)

end Seeker.Bench327

namespace Seeker.Copy327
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
open Cycle326 Run326 Binding326 Contact326 Trace327 Sums327

/-- Feed the actual closed answer into the old exchange-and-copy
    operation. No additional numerical decoder is installed. -/
def prefixAt (w : Offer) (s : Room) (c : Bool) (i : Index) :=
  closing (Contact326.prepare c (lane w s i))

def roomAt (s : Room) (c : Bool) (i : Index) :=
  closeAt (contact c (arrived s i))

def copiedWord (w : Offer) (s : Room) (c : Bool) (i : Index) :=
  (prefixAt w s c i).append coarseWord

def copiedRoom (s : Room) (c : Bool) (i : Index) :=
  coarseRoom (roomAt s c i)

def future (C : NNReal) (x : Room) (w : Offer) (s : Room) (c : Bool) (i : Index) :=
  remaining C x (copiedWord w s c i)

end Seeker.Copy327

namespace Seeker.Result327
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
open Cycle326 Run326 Binding326 Trace327 Sums327 Bench327 Copy327

/-- The four ordinary and four composite reads are serial. The eight
    copied inputs in the universal clause are separately offered histories. -/
def report (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room) : Prop :=
  let u := fourth false w
  let z := lastRoom false s
  paid C hr x u z ∧
  paid C hr x (first true u) (useRoom true true z) ∧
  paid C hr x (second true u) (afterTwo true z) ∧
  paid C hr x (third true u) (afterThree true z) ∧
  paid C hr x (fourth true u) (lastRoom true z) ∧
  remaining C x (fourth true u) = remaining C x w ∧
  paid C hr x ((fourth true u).append coarseWord) (coarseRoom (lastRoom true z)) ∧
  (∀ c i, paid C hr x (copiedWord w s c i) (copiedRoom s c i) ∧
    signAt (copiedRoom s c i) 1 = label c i) ∧
  (∀ c, ¬ Function.Injective (future C x w s c) ∧
    (passesThree (future C x w s c) ↔ c = true) ∧
    (passes (future C x w s c) ↔ c = true)) ∧
  (∀ i j, future C x w s true i = future C x w s true j ↔
    productReading (point i) = productReading (point j)) ∧
  Turn321.shared (future C x w s true)

end Seeker.Result327

namespace Seeker.Sweep327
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
open Cycle326 Binding326 Run326 Contact326

/-- Use one physical port throughout. The partner is respectively
    untouched or given one ordinary knock. -/
def entry (on : Bool) (z : Signs) : Index :=
  if on then slot false z else slot false (spin z) + togetherStep

def advance (r : Index → Signs) (z : Signs) := r (entry true (r (entry false z)))

/-- One uninterrupted sequence of eight contacts. Each pair starts
    at the result actually returned by the previous pair. -/
def agrees (r : Index → Signs) : Prop :=
  ∀ n : Fin 4,
    let z := (advance r)^[n.val] base
    r (entry false z) = spin^[n.val] base ∧
    advance r z = spin^[n.val+1] base

end Seeker.Sweep327

namespace Seeker.Execute327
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
open Cycle326 Run326 Contact326 Binding326 Taps327

/-- Each of the two bits is verified by an actual positive cell. -/
def readBoth (z : Signs) (w : Offer) :=
  (w.append (question false z.1)).append (question true z.2)

def idleContact (w : Offer) := closing (Contact326.prepare true w)

def idleRoom (s : Room) := closeAt (contact true s)

def idleCheck (z : Signs) (w : Offer) := readBoth z (idleContact w)

def pairWord (z : Signs) (w : Offer) := readBoth (spin z) (leg true false (idleCheck z w))

def pairRoom (s : Room) := nextRoom true false (idleRoom s)

/-- The checks are scheduled from the ordinary orbit in advance.
    The marks used as input are always the actual previous output. -/
def script (w : Offer) : ℕ → Offer
  | 0 => w
  | n+1 => pairWord (spin^[n] base) (script w n)

end Seeker.Execute327

namespace Seeker.Capacity327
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
open Cycle326 Binding326 Sweep327

/-- The sign returned to the ordinary ring may forget distinctions.
    It may not inspect the input again, the selected setting or the clock. -/
def supports {V : Type*} (R : Index → V) : Prop :=
  ∃ r : Index → Signs, (∀ i j, R i = R j → r i = r j) ∧ Sweep327.agrees r

end Seeker.Capacity327
