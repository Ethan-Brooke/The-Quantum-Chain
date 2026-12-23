/-
name: APFSeeker_two_fixed_links_that_sample_the_source_start_the_other_ring_at_the_second_or_at_the_fourth_update_with_the_same_settled_futures_part_2
title: Two fixed links that sample the source start the other ring at the second or at the fourth update, with the same settled futures, part 2
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 331 of the packet 350 to 353 (251 sources), Closet seeker/331/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 1. Two fixed links look at the source ring as it stands at every update. One starts the receiving ring at the second update and one at the fourth.
 2. Both rings end one forward quarter on. After any number of contacts the two links have the same paid futures at rest, at the same price.
 3. So a common direction of turn does not settle when the receiver answers. The receiver's own cells tell the two links apart on the way.
 4. A fixed reading of the source that changes in every knock changes at the first visible change of the signs just when, along each knock, equal
    visible signs give it equal values.
 Sources, in order: Compare331, Result331.
 This file is part 2 of 2. It holds what needs the second set of definitions: Compare331.reached, Result331.application, Result331.named.
note: Said of the original two-ring occupant and its alignment (actualJointTwo, alignTwo), or of the finite inputs named. Rows 4020 and 4021 have what that occupant does not meet; so these stand as calculations on it. That the counted joint must do such a test is not claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S331_TheTwoLinksThatSampleTheSourceAsItStands_part_2
import Definitions.Def_APFSeeker_S330_TheVisibleSignsOfARingOnTheWayToItsNextRest_part_1
import Definitions.Def_APFSeeker_S326_AReturnedAnswerHandedBackAtEitherPlaceAndTheTwoContacts
import Definitions.Def_APFSeeker_S321_TheFourReferencesTheCancellationPanelAndTheAnswersOfOneHeldPair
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

theorem reached (p : paid C hr x w s) (e : rings s = (ring 3,ring 1)) :
    comparison C hr x w s :=
  ⟨heldRuns p,event e,earlyTest p e,Sampled331.delayed p e,
    Inside331.signal e,Inside331.intermediate p e,Serial331.readBoth p e⟩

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

theorem application (p : paid C hr x w s) (e : patternOf s = (base,base)) :
    trial C hr x (setWord w) (setRoom s) := by
  obtain ⟨a,j⟩ := Two331.prepare p e
  exact ⟨a,j,Compare331.reached a j,Respond331.response j,Respond331.delay j,
    Boundary331.exactTiming,Boundary331.contrast⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    let hr := respects hc
    let x := start site b named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    satisfies C hr (flatFinish named83) ∧
    paid C hr x serveThenSettle89 (afterService89 named83) ∧
    ∃ (extra : Offer) (s : Room),
      let w := serveThenSettle89.append extra
      paid C hr x w s ∧ s.1 = (afterService89 named83).1 ∧
      signAt s 0 = (false,false) ∧ signAt s 1 = (false,false) ∧
      trial C hr x (setWord w) (setRoom s) := by
  intro hr x
  obtain ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,e,l,r,_⟩ := Certain316.named C hc b
  exact ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,e,l,r,application p (Prod.ext l r)⟩

end Seeker.Result331
