/-
name: APFSeeker_S339_TheMovesOfTheAnswerThatCarryATurnOfEachMember
title: The moves of the answer that carry a turn of each member
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 339 of the packet 350 to 353 (251 sources), Closet seeker/339/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 The definitions of trial 339, each under the author's own name and, where there is one, the author's own comment: Pair339.other,
    Pair339.codePair, Pair339.image, Pair339.left, Pair339.right, Pair339.both, Pair339.home, Pair339.inc, Pair339.twist, Moves339.Op,
    Moves339.move, Moves339.carry, Moves339.runOp, Moves339.runRot, Moves339.beforeOp, Moves339.afterOp, Cut339.record, Cut339.issued,
    Cut339.answer, Orbit339.small, Result339.trial, Carrier339.again, Carrier339.repeats, Carrier339.trial.
 Sources, in order: Pair339, Moves339, Cut339, Orbit339, Result339, Carrier339.
note: The original two-ring occupant and its alignment are used throughout. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S338_TheFirstRingLentForANewSignAndTakenBack
import Theorems.Thm_APFSeeker_one_fixed_wire_before_the_copy_keeps_the_product_through_it_and_another_that_keeps_the_conjugate_passes_the_same_three_endings_and_every_renewal
import Definitions.Def_APFSeeker_S326_AReturnedAnswerHandedBackAtEitherPlaceAndTheTwoContacts
import Definitions.Def_APFSeeker_S321_TheFourReferencesTheCancellationPanelAndTheAnswersOfOneHeldPair
import Definitions.Def_APFSeeker_S320_TheEightRawJointsPackedInTwoHeldRingsAndTheFifthPreparation
import Definitions.Def_APFSeeker_S336_ThreeReceiversWithOneAnswerAndDifferentSpareSigns
import Definitions.Def_APFSeeker_S335_TheSixReturnChecksTheSixteenOrderedPairsAndTheWordThatMeetsThem
import Theorems.Thm_APFSeeker_a_detectable_simultaneous_turn_and_any_loss_force_both_the_product_and_the_shared_turn
import Theorems.Thm_APFSeeker_a_loss_and_two_surviving_distinctions_force_the_product_even_for_arbitrary_answers
import Theorems.Thm_APFSeeker_all_original_fragments_preserve_agreement_including_their_execution_domains
import Theorems.Thm_APFSeeker_each_step_of_the_mark_meeting_preserves_the_carried_task_and_the_complete_three_key_bill
import Theorems.Thm_APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading
import Theorems.Thm_APFSeeker_repeated_original_services_retain_each_interior_cell_and_the_same_three_keys
import Theorems.Thm_APFSeeker_the_eight_paid_histories_obey_the_knock_condition_for_every_choice_of_the_last_wire

set_option autoImplicit false

namespace Seeker.Actual335
end Seeker.Actual335
namespace Seeker.Answer336
end Seeker.Answer336
namespace Astra.Apparatus316
end Astra.Apparatus316
namespace Astra.RecordRefinement316
end Astra.RecordRefinement316
namespace Astra.Renewal319
end Astra.Renewal319
namespace Seeker.Contact326
end Seeker.Contact326
namespace Seeker.Cut339
end Seeker.Cut339
namespace Seeker.Cycle326
end Seeker.Cycle326
namespace Seeker.Moves339
end Seeker.Moves339
namespace Seeker.Pair339
end Seeker.Pair339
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
namespace Seeker.Whole335
end Seeker.Whole335

namespace Seeker.Pair339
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

/-- Two encodings of one complete answer. The first ring is redundant
    in both. Swapping the two bits of a sign reverses its quarter count. -/
def other (c : Bool) (z : Signs) : Signs := if c then z else z.swap

def codePair (c : Bool) (z : Signs) : Pattern := (other c z,z)

def image (c : Bool) (a : Pattern) := codePair c (panelCode c a)

def left (a : Pattern) : Pattern := (spin a.1,a.2)

def right (a : Pattern) : Pattern := (a.1,spin a.2)

def both (a : Pattern) : Pattern := (spin a.1,spin a.2)

def home : Pattern := (base,base)

def inc (c : Bool) : ℕ := if c then 1 else 3

def twist (i j : ℕ) (a : Pattern) : Pattern := (spin^[i] a.1,spin^[j] a.2)

end Seeker.Pair339

namespace Seeker.Moves339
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
open Pair339

/-- One program used at every input. Its three possible instructions
    are made solely of ordinary ring knocks and exchange. -/
inductive Op where
  | first
  | second
  | exchange

def move : Op → Pattern → Pattern
  | .first => left
  | .second => right
  | .exchange => Prod.swap

def carry (c : Bool) : Op → Pattern → Pattern
  | .first => twist (inc c) 1
  | .second => twist 1 (inc c)
  | .exchange => Prod.swap

def runOp (first second : ℕ) (v : Offer) := Run326.straight second (turnsOf first v)

def runRot (first second : ℕ) (z : Room) := (after 1)^[second] (moved first z)

def beforeOp : Op → Offer → Offer
  | .first => runOp 1 0
  | .second => runOp 0 1
  | .exchange => fun v => v.append Frame194.exchangeWord

def afterOp (c : Bool) : Op → Offer → Offer
  | .first => runOp (inc c) 1
  | .second => runOp 1 (inc c)
  | .exchange => fun v => v.append Frame194.exchangeWord

end Seeker.Moves339

namespace Seeker.Cut339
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
open Pair339 Moves339

/-- A fixed native capture, independent of the input. -/
def record (c : Bool) := wireAt (Wire336.draw (image c))

def issued (c : Bool) (w : Offer) (a : Pattern) := (prep w a).append (record c)

def answer (c : Bool) (s : Room) (a : Pattern) := Wire336.out (image c) (initial s a)

end Seeker.Cut339

namespace Seeker.Orbit339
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
open Pair339

/-- The four values need not be on a particular ring. An arbitrary
    four-label code faithfully representing the reply suffices. -/
def small (R : Pattern → Pattern) : Prop :=
  ∃ tag : Pattern → Signs, ∀ a b, tag (R a) = tag (R b) → R a = R b

end Seeker.Orbit339

namespace Seeker.Result339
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
open Pair339 Moves339 Cut339

def trial (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room) : Prop :=
  Result338.trial C hr x w s ∧
  ∀ c : Bool,
    (∀ a, paid C hr x (issued c w a) (answer c s a) ∧ (answer c s a).1 = s.1 ∧
      patternOf (answer c s a) = image c a) ∧
    (∀ a z, response C x (issued c w) a = response C x (issued c w) z ↔
      panelCode c a = panelCode c z) ∧
    (Restore338.restorable C hr x (issued c w) (answer c s) ∧ Loan338.lend C hr x (issued c w)) ∧
    (∀ (j : Op) (a : Pattern),
      let v := beforeOp j (prep w a)
      let m := v.append (Cut339.record c)
      let n := afterOp c j (issued c w a)
      ∃ r t y : Room, paid C hr x v r ∧ patternOf r = move j a ∧
        paid C hr x m t ∧ paid C hr x n y ∧
        patternOf y = carry c j (image c a) ∧
        patternOf t = patternOf y ∧ t.1 = y.1 ∧ remaining C x m = remaining C x n) ∧
    (let v := runOp 1 1 (issued c w home)
     paid C hr x v (runRot 1 1 (answer c s home)) ∧
       ((∃ a, remaining C x v = response C x (issued c w) a) ↔ c = true))

end Seeker.Result339

namespace Seeker.Carrier339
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
open Astra.Renewal319 (renew readAfter namedGrid)
open Seeker.Repeat098 (repeatWord98)
open Answer336 Cut339

def again (n : ℕ) (V : Family) : Family := fun a => (V a).append (repeatWord98 n)

def repeats (C : NNReal) (hr : Respects C) (x : Room) (n : ℕ) (V : Family)
    (u : Pattern → Room) : Prop :=
  (∀ a, paid C hr x (V a) (u a) ∧
    (∃ t, Executes step (repeatWord98 n) (u a) t ∧
       Persistence307.paid C hr x (again n V a) t ∧
       ∀ j : Fin 18, value (t.2.2 j) = value ((u a).2.2 j)) ∧
    ∀ j : Fin 18, (remaining C x (again n V a) ⟨gTwo,cellTest90 j⟩ ↔
       remaining C x (V a) ⟨gTwo,cellTest90 j⟩) ∧
       ∀ ε, bill86 ε ((again n V a).append (cellTest90 j)) = 3*ε) ∧
  ∀ a d, response C x (again n V) a = response C x (again n V) d ↔
    response C x V a = response C x V d

def trial (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room) : Prop :=
  Result339.trial C hr x w s ∧
  ∀ n : ℕ,
    repeats C hr x n (prep w) (initial s) ∧
    Function.Injective (response C x (again n (prep w))) ∧
    ∀ c : Bool, repeats C hr x n (issued c w) (answer c s) ∧
      (∀ a d, response C x (again n (issued c w)) a = response C x (again n (issued c w)) d ↔
        panelCode c a = panelCode c d) ∧
      (response C x (again n (issued c w)) (one,base) =
        response C x (again n (issued c w)) (base,one) ↔ c = true)

end Seeker.Carrier339
