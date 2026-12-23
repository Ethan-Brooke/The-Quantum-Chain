/-
name: APFSeeker_the_first_change_a_ring_shows_is_forward_and_a_joint_whose_first_settled_answer_is_backward_has_already_shown_the_forward_one_part_2
title: The first change a ring shows is forward, and a joint whose first settled answer is backward has already shown the forward one, part 2
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 330 of the packet 350 to 353 (251 sources), Closet seeker/330/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 1. After its drive changes, a held ring's first visible change is the forward quarter turn, whatever the drive does next, and at one fixed update.
 2. So a settled answer one quarter back can come only after a forward one has been shown. The original gates make three forward quarters
    before they first settle there.
 3. Both cells can be read in turn on one paid history, one at the third update and one at the ninth.
 4. A receiver that must have the backward answer and is checked only when settled agrees with the reversed joint on all paid futures. The common
    order of the outputs separates them on the way.
 Sources, in order: Serial330, Witness330, Result330.
 This file is part 2 of 2. It holds what needs the second set of definitions: Serial330.bothRead, Witness330.offered, Witness330.exactLink, Result330.application, Result330.named.
note: Said of the original two-ring occupant and its alignment (actualJointTwo, alignTwo), or of the finite inputs named. Rows 4020 and 4021 have what that occupant does not meet; so these stand as calculations on it. That the counted joint must do such a test is not claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S330_TheVisibleSignsOfARingOnTheWayToItsNextRest_part_2
import Theorems.Thm_APFSeeker_a_receiver_that_keeps_all_eight_raw_joints_passes_the_full_service_and_every_renewal_and_the_old_copy_keeps_at_most_four_of_them
import Definitions.Def_APFSeeker_S326_AReturnedAnswerHandedBackAtEitherPlaceAndTheTwoContacts
import Theorems.Thm_APFSeeker_a_receiver_of_period_four_that_leaves_the_answer_alone_on_idle_and_needs_one_earlier_flag_has_the_forward_order_and_the_product
import Definitions.Def_APFSeeker_S321_TheFourReferencesTheCancellationPanelAndTheAnswersOfOneHeldPair
import Definitions.Def_APFSeeker_S327_TheOnePlaceSweepItsTracesAndTheRuleForTheReturnedAnswer
import Definitions.Def_APFSeeker_S328_ThePlainPanelTheKeptBitAndTheGateThatClosesOnIt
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
namespace Seeker.Cycle326
end Seeker.Cycle326
namespace Seeker.Drive330
end Seeker.Drive330
namespace Seeker.Impulse330
end Seeker.Impulse330
namespace Seeker.Motion330
end Seeker.Motion330
namespace Seeker.Pulse330
end Seeker.Pulse330
namespace Seeker.Read330
end Seeker.Read330
namespace Seeker.Rival329
end Seeker.Rival329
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
namespace Seeker.Serial330
end Seeker.Serial330
namespace Seeker.Single330
end Seeker.Single330
namespace Seeker.Visible330
end Seeker.Visible330

namespace Seeker.Serial330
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
open Motion330 Pulse330 Drive330 Visible330 Read330

/-- Actually read the two positive cells in succession. They are
    different signs on the same physical ring, at updates 3 and 9. -/
theorem bothRead (p : paid C hr x w s) (k : Fin 2) (z : signAt s k = base) :
    ¬remaining C x w ⟨gTwo,tap k false⟩ ∧
    Persistence307.paid C hr x ((post w k early).append (tap k false)) (arrive k s early) ∧
    signAt (arrive k s early) k = Cycle326.one ∧
    signAt (arrive k s back) k = Cycle326.three ∧
    ¬remaining C x (post w k back) ⟨gTwo,tap k false⟩ ∧
    paid C hr x (checked w k) (arrive k s back) ∧
    remaining C x (checked w k) = remaining C x (post w k back) := by
  obtain ⟨f,g⟩ := Pulse330.control _ (p.2.2.1.2.2 k) z
  have l := (visible s k early).trans f
  have r := (visible s k back).trans g
  have q := (atArrival p k early false).2 (by rw [l]; rfl)
  have a : drawn (arrive k s early) :=
    fun j => (congrArg value (congrFun (actual k s early).2.2.2.1 j)).trans (p.2.2.1.2.1 j)
  have t := continueFrom q a k rest
  rw [← following] at t
  have e := (other p k).1
  have u := Read330.read t k true e.2.2.1.2.1 (by change answer true (signAt (arrive k s back) k) = _; rw [r]; rfl)
  have paidRead : paid C hr x (checked w k) (arrive k s back) := ⟨u.1,u.2.1,e.2.2.1,u.2.2.2⟩
  refine ⟨?_,q,l,r,?_,paidRead,(Held320.samePattern paidRead e rfl rfl).2.1⟩
  · rw [guard (Meet317.weaken p),z]
    decide
  · rw [guard (Meet317.weaken e),r]
    decide

end Seeker.Serial330

namespace Seeker.Witness330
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
open Drive330 Read330 Pulse330 Single330
open Rival329 (code)

theorem offered (p : paid C hr x w s) (k : Fin 2) (z : signAt s k = base) :
    single C x w k Pulse330.early := by
  have a := Meet317.weaken p
  have b := Drive330.complete p k Pulse330.early
  have f := (Serial330.bothRead p k z).2.2.1
  constructor
  · intro h
    have d := (identifies a b k).mp h
    rw [z,f] at d
    exact (by decide : base ≠ Cycle326.one) d
  · intro n hn
    left
    apply (identifies (Drive330.complete p k (Pulse330.early.take n)) a k).mpr
    cases n with
    | zero => rfl
    | succ n =>
      rw [Pulse330.early,List.take_succ_cons]
      apply (Visible330.compelled p k ([false,true].take n)).2.1
      rw [z,List.length_take]
      change min n 2 < 2
      change n+1 < 3 at hn
      omega

/-- On the reached base sector this operational request costs precisely
    the first heading comparison, no less. -/
theorem exactLink (p : paid C hr x w s) (e : patternOf s = (base,base))
    (f : Signs → Signs) : linked C x w f ↔ f base = Cycle326.one := by
  refine ⟨anchor p e f, fun q => ?_⟩
  have z : signAt s 1 = base := congrArg Prod.snd e
  obtain ⟨_,_,_,_,_,a,_,k⟩ := Visits329.events p e f (0,true)
  refine ⟨Pulse330.early,offered p 1 z,(identifies (Drive330.complete p 1 Pulse330.early) (Meet317.weaken a) 1).mpr ?_⟩
  have b := (congrArg Prod.snd k).symm
  rw [((Serial330.bothRead p 1 z).2.2.1),← q]
  refine Eq.trans ?_ b
  change f base = code f (Sweep327.entry true base)
  rw [Rival329.lookup]
  rfl

end Seeker.Witness330

namespace Seeker.Result330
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
open Drive330 Read330 Pulse330 Impulse330 Single330 Serial330
open Rival329 (code)
open Cycle326 (fourAt)

theorem application (p : paid C hr x w s) (e : patternOf s = (base,base)) :
    trial C hr x w s := by
  have z (k : Fin 2) : signAt s k = base := by
    fin_cases k
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  refine ⟨Result329.application p e,Visible330.compelled p,Serial330.other p,
    fun k => Serial330.bothRead p k (z k),Fork330.branches p,
    Return330.firstReturn p,Repeat330.matchesAll p e,
    Three330.allForward p,forced p,
    Witness330.exactLink p e,?_,shortRoute p e,?_⟩
  · intro h
    exact (by decide : Reverse329.reverseTurn base ≠ Cycle326.one) (anchor p e _ h)
  · intro V inst f t R a j c m
    exact additiveRoute p e f t R a j c m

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
      trial C hr x w s := by
  intro hr x
  obtain ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,e,l,r,_⟩ := Certain316.named C hc b
  exact ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,e,l,r,application p (Prod.ext l r)⟩

end Seeker.Result330
