/-
name: APFSeeker_S319_TheWiresThatWriteTheProductOrTheConjugateBeforeTheCopyAndTheRenewedService
title: The wires that write the product or the conjugate before the copy, and the renewed service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker, with Void's Renewal319; trial 319 of the packet 350 to 353 (251 sources), Closet seeker/319/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 The definitions of trial 319, each under the author's own name and, where there is one, the author's own comment: Serial319.route,
    Serial319.saved, Serial319.readBack, Serial319.chooseBits, Serial319.ports, Serial319.display, Serial319.openWire, Serial319.openStep,
    Serial319.unpack, Serial319.finalRoom, Serial319.complete, Serial319.label, Serial319.fine, Serial319.doubleRoom, Serial319.doubleWord,
    Serial319.preserved, Duty319.cellQ, Duty319.oldQ, Duty319.tests, Other319.wire, Other319.lead, Other319.mirror, Other319.other,
    Other319.output, Other319.quarter, Astra.Renewal319.namedGrid, Astra.Renewal319.variantWord, Astra.Renewal319.variantRoom.
 Sources, in order: Serial319, Duty319, Other319, Renewal319.
note: The original two-ring occupant and its alignment are used throughout. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S318_TheEndingsAfterTheCopyAndTheirRawJoints
import Theorems.Thm_APFSeeker_one_ending_kept_and_two_merged_by_a_fixed_exchange_and_copy_on_one_paid_history_with_every_later_answer_of_the_kept_one_the_same
import Theorems.Thm_APFSeeker_a_detectable_simultaneous_turn_and_any_loss_force_both_the_product_and_the_shared_turn
import Theorems.Thm_APFSeeker_a_loss_and_two_surviving_distinctions_force_the_product_even_for_arbitrary_answers
import Theorems.Thm_APFSeeker_all_original_fragments_preserve_agreement_including_their_execution_domains
import Theorems.Thm_APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading
import Theorems.Thm_APFSeeker_repeated_original_services_retain_each_interior_cell_and_the_same_three_keys

set_option autoImplicit false

namespace Astra.Apparatus316
end Astra.Apparatus316
namespace Astra.RecordRefinement316
end Astra.RecordRefinement316
namespace Seeker.Other319
end Seeker.Other319
namespace Seeker.Serial319
end Seeker.Serial319
namespace Seeker.Void318
end Seeker.Void318

namespace Seeker.Serial319
open Seeker.Void318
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

/-- First save the signed joint in the second ring, then run 316 unchanged. -/
def route (w : Offer) := (w.append (storeWord none)).append coarseWord

def saved (s : Room) := coarseRoom (stored none s)

def readBack (s : Room) := decode (signAt s 1)

/-- The second ring of the twins carries the two saved signs. Both positions
    are read by the same fixed wire on every run. -/
def chooseBits (f : Signs → Bool) : Expr :=
  let row := fun a => selectE (.var 19) (Keep233.literal (f (a,true))) (Keep233.literal (f (a,false)))
  selectE (.var 15) (row true) (row false)

/-- Fix a representative of each of the four signed products. -/
def ports (u : Signs) : Pattern :=
  if u = (false,false) then ((true,true),(true,true)) else (u,(false,false))

def display (u : Signs) (j : Fin 18) : Bool :=
  if j.val < 9 then cell (ports u).1 (j+9) else cell (ports u).2 j

def openWire : Wire twoModulators.dims :=
  (fun _ => .cross .blank, fun j => chooseBits (fun u => display u j))

def openStep : Offer := .single (.marks (0,0) (.wire twoModulators openWire))

def unpack (z : Room) : Room := (z.1,runWire twoModulators.dims openWire z.2)

def finalRoom (s : Room) := unpack (saved s)

def complete (w : Offer) := (route w).append openStep

/-- The three fine endings already lie in the chosen section. -/
def label : Ending → Signs
  | .kept => (false,false)
  | .oneKnock => (true,false)
  | .threeKnocks => (false,true)

def fine (w : Offer) (s : Room) (i : Ending) :=
  Astra.RecordRefinement316.history (afterB w s) s i

def doubleRoom (z : Room) := after 1 (after 0 z)

def doubleWord (v : Offer) := (v.append (nativeWord 0)).append (nativeWord 1)

def preserved (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room) : Prop :=
  (∀ i : Ending, let v := fine w s i
    let z := finish s i
    paid C hr x v z ∧ paid C hr x (complete v) (finalRoom z) ∧
    ReturnTest.agrees (finalRoom z) z ∧ remaining C x (complete v) = remaining C x v ∧
    (∀ E : Mx 2, chance (finalRoom z) E = chance z E) ∧
    (remaining C x (complete v) ⟨gTwo,cellTest90 17⟩ ↔ i = .kept) ∧
    (remaining C x (complete v) ⟨gTwo,cellTest90 12⟩ ↔ i ≠ .kept) ∧
    chance (finalRoom z) (screen (after 0 s)) = firstReading i) ∧
  (let u := doubleWord (fine w s .kept)
   let z := doubleRoom (finish s .kept)
   paid C hr x u z ∧ paid C hr x (complete u) (finalRoom z) ∧
   remaining C x (complete u) ⟨gTwo,cellTest90 12⟩ ∧
   ∀ ε, bill86 ε ((complete u).append (cellTest90 12)) = 3 * ε)

end Seeker.Serial319

namespace Seeker.Duty319
open APFOne APFPaper1.Continuation
open Seeker.Dispatch (Room)
open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132
open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315
open Seeker.Reuse116 (remaining)
open Seeker.Families090 (cellTest90)
open Astra.RecordRefinement316 Astra.Apparatus316
open APFSib.JointSheets
open Seeker.Close318 Seeker.Serial319
variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

def cellQ : WordFrom Fr gTwo := ⟨gTwo,cellTest90 12⟩

def oldQ (s : Room) : WordFrom Fr gTwo :=
  ⟨gTwo,detector (patternOf (after 0 s))⟩

/-- The transfer demanded of a candidate. No equalities between its turns
    are postulated. The second calibration uses the extra double-knock run. -/
def tests (C : NNReal) (x : Room) (w : Offer) (s : Room)
    (R : Index → WordFrom Fr gTwo → Prop) : Prop :=
  let v := fine w s .kept
  (R 0 cellQ ↔ remaining C x (v.append coarseWord) cellQ) ∧
  (R togetherStep cellQ ↔ remaining C x ((doubleWord v).append coarseWord) cellQ) ∧
  (R firstStep (oldQ s) ↔ remaining C x (fine w s .oneKnock) (oldQ s)) ∧
  (R (3,0) (oldQ s) ↔ remaining C x (fine w s .threeKnocks) (oldQ s))

end Seeker.Duty319

namespace Seeker.Other319
open APFOne APFPaper1.Continuation
open LawsOfForm
open APFMark.Inside (Wire twoModulators runWire firstOf secondOf)
open APFOne.OccupiedFlight (charge)
open Seeker.Domain089 (context89)
open Seeker.Dispatch (Room keys)
open APFPaper5.K1.SideAndRing (held)
open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132
open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315
open Seeker.Reuse116 (remaining)
open Seeker.Families090 (cellTest90)
open Astra.RecordRefinement316 Astra.Apparatus316
open APFSib.JointSheets
open Seeker.Serial319
variable {C : NNReal} {hr : Respects C} {x y s t : Room} {w v : Offer}

/-- Exchange just the two signs of the second ring. The input signs of all
    three original fine endings are fixed by this exchange. -/
def wire : Wire twoModulators.dims :=
  (fun _ => .cross .blank, fun j =>
    if j.val < 9 then .var (2+j.val) else chooseBits (fun u => cell u.swap j))

def lead : Offer := .single (.marks (0,0) (.wire twoModulators wire))

def mirror (s : Room) : Room := (s.1,runWire twoModulators.dims wire s.2)

def other (w : Offer) := complete (w.append lead)

def output (s : Room) := finalRoom (mirror s)

def quarter (z : GaussianInt) : GaussianInt := ⟨-z.im,z.re⟩

end Seeker.Other319

namespace Astra.Renewal319
open APFOne APFPaper1.Continuation
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (afterService89 serveThenSettle89)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Pair083 (named83 reached83)
open Seeker.Return (satisfies cls)
open Seeker.Repeat098 (end98 repeatWord98)
open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132
open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316
open Seeker.Reuse116 (remaining)
open Seeker.Families090 (cellTest90)
open Seeker.Serial319 (fine complete finalRoom doubleWord doubleRoom)
open Seeker.Other319 (other output)
open Astra.RecordRefinement316 (Ending finish readings)
open LawsOfForm (value)
variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

def namedGrid (s : Room) := s.1 = (afterService89 named83).1

def variantWord (product : Bool) (v : Offer) := if product then complete v else other v

def variantRoom (product : Bool) (z : Room) := if product then finalRoom z else output z

end Astra.Renewal319
