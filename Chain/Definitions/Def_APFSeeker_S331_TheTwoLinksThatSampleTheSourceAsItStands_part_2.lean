/-
name: APFSeeker_S331_TheTwoLinksThatSampleTheSourceAsItStands_part_2
title: The two links that sample the source as it stands, part 2
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 331 of the packet 350 to 353 (251 sources), Closet seeker/331/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 The definitions of trial 331 that need its first theorems, each under the author's own name and, where there is one, the author's own comment:
    Compare331.comparison, Result331.trial.
 Sources, in order: Compare331, Result331.
note: The original two-ring occupant and its alignment are used throughout. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_fixed_links_that_sample_the_source_start_the_other_ring_at_the_second_or_at_the_fourth_update_with_the_same_settled_futures_part_1
import Definitions.Def_APFSeeker_S326_AReturnedAnswerHandedBackAtEitherPlaceAndTheTwoContacts
import Definitions.Def_APFSeeker_S321_TheFourReferencesTheCancellationPanelAndTheAnswersOfOneHeldPair
import Definitions.Def_APFSeeker_S330_TheVisibleSignsOfARingOnTheWayToItsNextRest_part_1
import Definitions.Def_APFSeeker_S319_TheWiresThatWriteTheProductOrTheConjugateBeforeTheCopyAndTheRenewedService
import Theorems.Thm_APFSeeker_a_detectable_simultaneous_turn_and_any_loss_force_both_the_product_and_the_shared_turn
import Theorems.Thm_APFSeeker_a_loss_and_two_surviving_distinctions_force_the_product_even_for_arbitrary_answers
import Theorems.Thm_APFSeeker_each_step_of_the_mark_meeting_preserves_the_carried_task_and_the_complete_three_key_bill
import Theorems.Thm_APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading
import Theorems.Thm_APFSeeker_the_eight_paid_histories_obey_the_knock_condition_for_every_choice_of_the_last_wire

set_option autoImplicit false

namespace Seeker.After331
end Seeker.After331
namespace Astra.Apparatus316
end Astra.Apparatus316
namespace Astra.RecordRefinement316
end Astra.RecordRefinement316
namespace Seeker.Compare331
end Seeker.Compare331
namespace Seeker.Inside331
end Seeker.Inside331
namespace Seeker.March331
end Seeker.March331
namespace Seeker.Motion330
end Seeker.Motion330
namespace Seeker.Native331
end Seeker.Native331
namespace Seeker.Pair331
end Seeker.Pair331
namespace Seeker.Pulse330
end Seeker.Pulse330
namespace Seeker.Read330
end Seeker.Read330
namespace Seeker.Respond331
end Seeker.Respond331
namespace Seeker.Sample331
end Seeker.Sample331
namespace Seeker.Sampled331
end Seeker.Sampled331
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
namespace Seeker.Sense331
end Seeker.Sense331
namespace Seeker.Two331
end Seeker.Two331

namespace Seeker.Compare331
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
open Native331 March331 Pulse330 Two331 After331 Sense331
open Inside331 (home)
open Read330 (tap)

def comparison (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room) : Prop :=
  paidRuns C hr x w s ∧
  (∀ d, signAt (cut d s 1) 1 = Cycle326.two ∧
    signAt (cut d s 2) 1 = Cycle326.three ∧
    (rings (cut d s 2)).2 = rawAt 1 2 ∧
    (rings (cut d s 2)).1.1 = d ∧
    signAt (cut d s 4) 0 = (if d then base else Cycle326.one)) ∧
  (∀ d, (remaining C x (path w d 2) ⟨gTwo,Cells151.readCell (.inr 0)⟩ ↔ d = true) ∧
    (remaining C x (path w d 4) ⟨gTwo,tap 0 false⟩ ↔ d = false)) ∧
  (∀ d, (rings (Sampled331.cut d s 2)).2 = rawAt 1 2 ∧
    (rings (Sampled331.cut d s 2)).1.1 = d ∧
    (remaining C x (Sampled331.path w d 4) ⟨gTwo,Read330.tap 0 false⟩ ↔ d = false)) ∧
  ((rings (cut false s 2)).2 = (rings (cut true s 2)).2 ∧
    (rings (cut true s 2)).1 = (rings s).1 ∧
    (rings (cut true s 3)).1 = (rings s).1 ∧
    (rings (cut false s 2)).1 ≠ (rings s).1) ∧
  (let a := cut true s 3
    let b := cut true s 4
    patternOf a = patternOf b ∧
    (rings a).1.1 = true ∧ (rings b).1.1 = false ∧
    sense true (rings a).2 ≠ sense true (rings b).2 ∧
    remaining C x (path w true 3) ⟨gTwo,home 11⟩ ∧
    ¬remaining C x (path w true 4) ⟨gTwo,home 11⟩ ∧
    remaining C x (path w true 3) ≠ remaining C x (path w true 4)) ∧
  (Persistence307.paid C hr x (Serial331.witness w) (cut true s 3) ∧
    paid C hr x (Serial331.serial w) (cut true s 7) ∧
    remaining C x (Serial331.serial w) = remaining C x (path w false 7))

end Seeker.Compare331

namespace Seeker.Result331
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
open Native331 Pulse330 Two331 Sense331 Compare331
open Respond331 (rx tx lastSample)
open Pair331 (between turnIf)
open Sample331 (pushAt)
open Sampled331 (cut)
open Motion330 (seen)

def trial (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room) : Prop :=
  paid C hr x w s ∧ rings s = (ring 3,ring 1) ∧ comparison C hr x w s ∧
  (∀ d,
    let r := cut d s 1
    rx r = ring 3 ∧ seen (tx r) = Cycle326.two ∧
    rx (pushAt d r) = ring 3 ∧ rx (between d r) = ring 3 ∧
    seen (tx (between d r)) = Cycle326.three ∧
    rx (lastSample d r) = turnIf (!d) (ring 3)) ∧
  (
    let r := cut true s 3
    rx r = ring 3 ∧ seen (tx r) = Cycle326.three ∧
    rx (pushAt true r) = ring 3 ∧ rx (between true r) = ring 3 ∧
    seen (tx (between true r)) = Cycle326.three ∧
    rx (lastSample true r) = trigger (ring 3)) ∧
  (∀ g, Scope331.active g → (Scope331.timed g ↔ Scope331.visible g)) ∧
  (
    (∀ d, Scope331.active (sense d)) ∧
    (∀ r, held r → sense false r = sense true r) ∧
    Scope331.timed (sense false) ∧ ¬Scope331.timed (sense true))

end Seeker.Result331
