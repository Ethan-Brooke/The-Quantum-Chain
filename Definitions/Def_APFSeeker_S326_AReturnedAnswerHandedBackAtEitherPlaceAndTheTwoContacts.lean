/-
name: APFSeeker_S326_AReturnedAnswerHandedBackAtEitherPlaceAndTheTwoContacts
title: A returned answer handed back at either place, and the two contacts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 326 of the packet 350 to 353 (251 sources), Closet seeker/326/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 The definitions of trial 326, each under the author's own name and, where there is one, the author's own comment: Cycle326.fourAt,
    Cycle326.one, Cycle326.two, Cycle326.three, Cycle326.nextFrom, Cycle326.tab, Cycle326.slot, Cycle326.inputs, Contact326.returnLead,
    Contact326.closeAt, Contact326.closing, Contact326.present, Contact326.presented, Contact326.offeredPair, Contact326.prepare,
    Contact326.contact, Contact326.panelCode, Run326.leg, Run326.nextRoom, Run326.drive, Run326.path, Run326.atRound, Run326.straight,
    Binding326.bits, Binding326.label, Binding326.reuse, Binding326.recorded, Serial326.halfRead, Serial326.lap, Serial326.finishLap,
    Serial326.serial, Result326.represents, Result326.trial, Control326.adjust, Control326.adjusted, Control326.newLabel, Control326.walk,
    Control326.room.
 Sources, in order: Cycle326, Contact326, Run326, Binding326, Serial326, Result326, Control326.
note: The original two-ring occupant and its alignment are used throughout. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S321_TheFourReferencesTheCancellationPanelAndTheAnswersOfOneHeldPair
import Definitions.Def_APFSeeker_S319_TheWiresThatWriteTheProductOrTheConjugateBeforeTheCopyAndTheRenewedService
import Definitions.Def_APFSeeker_S320_TheEightRawJointsPackedInTwoHeldRingsAndTheFifthPreparation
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
namespace Seeker.Binding326
end Seeker.Binding326
namespace Seeker.Contact326
end Seeker.Contact326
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
namespace Seeker.Serial326
end Seeker.Serial326

namespace Seeker.Cycle326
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

/-- A single autonomous drive returns on the fourth use but not on the second.
    This says nothing about the direction, the order of visits or the answers. -/
def fourAt (f : Signs → Signs) : Prop :=
  f (f (f (f base))) = base ∧ f (f base) ≠ base

def one : Signs := (true,false)

def two : Signs := (true,true)

def three : Signs := (false,true)

/-- The common images of the two odd positions determine the first visit
    of any four-cycle. This is the six possible cycles, not six chosen encoders. -/
def nextFrom (b d : Signs) : Signs :=
  if (b = two ∧ d = base) ∨ (b = three ∧ d = two) then one else
  if (b = three ∧ d = base) ∨ (b = base ∧ d = one) then two else three

def tab (a b c d : Signs) (s : Signs) : Signs :=
  if s.1 then (if s.2 then c else b) else (if s.2 then d else a)

/-- One common output code. True feeds it to the first position, false
    to the second. The opposite position holds the same fixed one. -/
def slot (left : Bool) : Signs → Index :=
  fun a => if a.1 then (if a.2 then (if left then secondStep else firstStep) + halfStep else togetherStep)
    else (if a.2 then hiddenStep
      else if left then secondStep else firstStep)

def inputs (left : Bool) (a : Signs) : Pattern :=
  if left then (a,one) else (one,a)

end Seeker.Cycle326

namespace Seeker.Contact326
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

/-- One decoder for either orientation and either return position. Only
    the cancellation flags are available. The second position carries the answer. -/
def returnLead : Lead :=
  (fun _ => .cross .blank,fun j => Decode321.choose (fun k => Keep233.cell k j))

def closeAt (s : Room) := runAt returnLead (Flag321.marked false s)

def closing (w : Offer) := (Flag321.setting false w).append (wireAt returnLead)

/-- The knocked ring supplies the fixed mark. The answer in the other
    ring is returned untouched, with an actual exchange for the other port. -/
def present (left : Bool) (w : Offer) :=
  if left then (w.append (nativeWord 0)).append Frame194.exchangeWord
  else w.append (nativeWord 0)

def presented (left : Bool) (s : Room) :=
  if left then exchangeRoom (after 0 s) else after 0 s

def offeredPair (left : Bool) (a : Signs) : Pattern :=
  if left then (a,spin base) else (spin base,a)

def prepare (crossed : Bool) (w : Offer) :=
  if crossed then w.append Other319.lead else w

def contact (crossed : Bool) (s : Room) :=
  if crossed then Other319.mirror s else s

def panelCode (crossed : Bool) (ab : Pattern) : Signs :=
  quiet (if crossed then reverseRight ab else ab)

end Seeker.Contact326

namespace Seeker.Run326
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
open Cycle326 Contact326

/-- The same three operations in each round. Knock the reset ring, feed
    the previous answer to the selected slot, and return the detected flag. -/
def leg (crossed left : Bool) (w : Offer) :=
  closing (Contact326.prepare crossed (present left w))

def nextRoom (crossed left : Bool) (s : Room) :=
  closeAt (contact crossed (presented left s))

def drive (crossed left : Bool) (a : Signs) :=
  panelCode crossed (offeredPair left a)

def path (c l : Bool) (n : ℕ) (w : Offer) := (leg c l)^[n] w

def atRound (c l : Bool) (n : ℕ) (s : Room) := (nextRoom c l)^[n] s

/-- A word made only from actual knocks, without the joint reader. -/
def straight (n : ℕ) (w : Offer) := (fun u : Offer => u.append (nativeWord 1))^[n] w

end Seeker.Run326

namespace Seeker.Binding326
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
open Cycle326 Run326 Contact326

/-- A state label on the eight raw joints, in one dictionary on both ports. -/
def bits (z : GaussianInt) : Signs := (decide (z.re + z.im < 0),decide (z.im - z.re < 0))

def label (c : Bool) (i : Index) : Signs :=
  bits (if c then productReading (point i) else Other319.quarter (conjReading (point i)))

variable {V : Type*}

/-- The same four state labels describe exactly the observable distinctions.
    Return at step four and absence of a return at step two suffice. -/
def reuse (R : Index → V) : Prop :=
  ∃ r : Index → Signs, (∀ i j, R i = R j ↔ r i = r j) ∧
    ∀ l, fourAt (r ∘ slot l)

def recorded (C : NNReal) (x : Room) (w : Offer) (s : Room) (c : Bool) (i : Index) :=
  remaining C x (closing (Contact326.prepare c (lane w s i)))

end Seeker.Binding326

namespace Seeker.Serial326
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
open Cycle326 Run326 Binding326
open Seeker.Fifth321 (oldBit)

def halfRead (c l : Bool) (w : Offer) := (path c l 2 w).append oldBit

def lap (c l : Bool) (w : Offer) := path c l 2 (halfRead c l w)

def finishLap (c l : Bool) (s : Room) := atRound c l 2 (atRound c l 2 s)

/-- One typed history visits both ports, with an actual positive read
    at the midpoint of each lap. No restart, answer-dependent word or spare key. -/
def serial (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room) (c : Bool) : Prop :=
  let v := lap c true w
  let t := finishLap c true s
  let z := atRound c false 2 t
  let u := path c false 2 v
  paid C hr x (halfRead c true w) (atRound c true 2 s) ∧
  paid C hr x v t ∧ remaining C x v = remaining C x w ∧
  paid C hr x u z ∧
  (remaining C x u ⟨gTwo,oldBit⟩ ↔ c = true) ∧
  (c = true →
    paid C hr x (halfRead c false v) z ∧
    paid C hr x (lap c false v) (finishLap c false t) ∧
    remaining C x (lap c false v) = remaining C x w)

end Seeker.Serial326

namespace Seeker.Result326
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
open Cycle326 Run326 Serial326 Binding326
variable {V : Type*}

/-- Preserve only which visits have returned to the original ordinary
    knock profile. No numerical answer, direction or detector label is fixed. -/
def represents (C : NNReal) (x : Room) (w : Offer) (r : Index → Signs) : Prop :=
  ∀ l n, (r ∘ slot l)^[n] base = base ↔
    remaining C x (straight n w) = remaining C x w

def trial (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room) : Prop :=
  (∀ n, paid C hr x (straight n w) ((after 1)^[n] s)) ∧
  (∀ c l n, paid C hr x (path c l n w) (atRound c l n s)) ∧
  (∀ c, serial C hr x w s c) ∧
  (∀ l n, remaining C x (path true l n w) = remaining C x (straight n w)) ∧
  (∀ c i, let z := Contact326.contact c (arrived s i)
    paid C hr x (Contact326.closing (Contact326.prepare c (lane w s i))) (Contact326.closeAt z) ∧
    patternOf (Contact326.closeAt z) = (base,label c i)) ∧
  (∀ c, reuse (recorded C x w s c) ↔ c = true) ∧
  represents C x w (label true) ∧
  (∀ i j, recorded C x w s true i = recorded C x w s true j ↔
    productReading (point i) = productReading (point j)) ∧
  Turn321.shared (recorded C x w s true) ∧
  ∀ r : Index → Signs,
    (∀ i j, recorded C x w s false i = recorded C x w s false j → r i = r j) →
    ¬ represents C x w r

end Seeker.Result326

namespace Seeker.Control326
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
open Cycle326 Run326 Contact326

/-- A sharp control. After the plain receiver has closed, the chosen port
    is known to the experimenter. The extra words differ by port only. -/
def adjust (left : Bool) (w : Offer) :=
  ((Contact326.prepare (!left) w).append (nativeWord 1)).append (nativeWord 1)

def adjusted (left : Bool) (s : Room) :=
  after 1 (after 1 (contact (!left) s))

def newLabel (left : Bool) (a : Signs) :=
  spin (spin (if left then a else a.swap))

def walk (l : Bool) (n : ℕ) (w : Offer) :=
  (fun u => adjust l (leg false l u))^[n] w

def room (l : Bool) (n : ℕ) (s : Room) :=
  (fun z => adjusted l (nextRoom false l z))^[n] s

end Seeker.Control326
