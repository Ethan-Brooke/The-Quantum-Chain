/-
APF Foundation Ledger — private research, Seeker 234
name: APFSeeker_the_test_for_the_shared_turn_on_every_paid_pair_from_the_original_service
title: The joint test is equivalent to sharing on the paid source and both recorders have the same original writer task and price
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 233.
statement: The joint test is equivalent to sharing on the paid source and both recorders have the same original writer task and price.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_a_detected_half_turn_keeps_all_four_classes_of_the_selected_product
import Theorems.Thm_APFSeeker_the_complete_paid_future_reads_exactly_the_selected_product_and_the_same_offer_resets_its_forms
import Theorems.Thm_APFSeeker_the_diagonal_turn_and_its_control_answer_the_same_actual_check_differently_at_the_original_price

set_option autoImplicit false

namespace Seeker.Hand234

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233

theorem reachedLaw {A : Type} {C : NNReal} {hr : Respects C} {x s : Room}
    {w : Word Fr gTwo gTwo} (p : paid C hr x w s) {F : Signs → Signs → A} :
    share C hr x F ↔ commonTurn F := by
  refine ⟨moving p F,?_⟩
  intro g v t q
  have h := q.2.2.1.2.2
  unfold onPair
  rw [signTurn t h 0,signTurn t h 1,signOther t 0 1 (by decide),signOther t 1 0 (by decide)]
  exact g _ _

theorem reachedDiagonal {A : Type} {C : NNReal} {hr : Respects C} {x s : Room}
    {w : Word Fr gTwo gTwo} (p : paid C hr x w s) (F : Signs → Signs → A) :
    diagonal F ↔ ∃ (v : Word Fr gTwo gTwo) (t : Room),
      paid C hr x v t ∧ paid C hr x (v.append both) (together t) ∧
      onPair F (together t) ≠ onPair F t := by
  constructor
  · rintro ⟨a,b,n⟩
    obtain ⟨v,t,q,_,l,r,_⟩ := sixteen p a b
    refine ⟨v,t,q,bothPaid q,?_⟩
    unfold onPair
    rw [(bothSigns q).1,(bothSigns q).2,l,r]
    exact n
  · rintro ⟨v,t,q,_,n⟩
    unfold onPair at n
    rw [(bothSigns q).1,(bothSigns q).2] at n
    exact ⟨_,_,n⟩

theorem criterion {A : Type} {C : NNReal} {hr : Respects C} {x s : Room}
    {w : Word Fr gTwo gTwo} (p : paid C hr x w s) (F : Signs → Signs → A)
    (h : stable F) (l : lost F) (r : seesHalf F) :
    share C hr x F ↔ ∃ (v : Word Fr gTwo gTwo) (t : Room),
      paid C hr x v t ∧ paid C hr x (v.append both) (together t) ∧
      onPair F (together t) ≠ onPair F t :=
  (reachedLaw p).trans ((onlyOne h l r).trans (reachedDiagonal p F))

theorem neitherChosen {C : NNReal} {hr : Respects C} {x s : Room}
    {w : Word Fr gTwo gTwo} (p : paid C hr x w s) (diff : Bool) :
    stable (result diff) ∧ lost (result diff) ∧ seesHalf (result diff) ∧
      (share C hr x (result diff) ↔ diff = false) ∧
      paid C hr x (w.append (recorder diff)) (finish diff s) := by
  have h := twoStable diff
  have l := twoLost diff
  have a := bothSeeHalf diff
  refine ⟨h,l,a,?_,recordPaid p diff⟩
  rw [reachedLaw p,onlyOne h l a]
  cases diff
  · exact ⟨fun _ => rfl, fun _ => ⟨_,_,sumMoves (false,false) (false,false)⟩⟩
  · constructor
    · rintro ⟨u,v,n⟩
      exact (n (differenceStays u v)).elim
    · intro e
      cases e

theorem named234 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := start site b named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ InClass C gTwo x sameWord.val ∧
    Executes step Coupling.trial x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    satisfies C hr (flatFinish named83) ∧
    paid C hr x serveThenSettle89 (afterService89 named83) ∧
    ∃ (v : Word Fr gTwo gTwo) (t : Room), paid C hr x v t ∧
      signAt t 0 = (false,false) ∧ signAt t 1 = (false,false) ∧
      paid C hr x (v.append both) (together t) ∧
      ∀ diff : Bool,
        (share C hr x (result diff) ↔ diff = false) ∧
        paid C hr x ((v.append (recorder diff)).append probe) (readAt (finish diff t)) ∧
        paid C hr x ((v.append both).append (recorder diff)) (finish diff (together t)) ∧
        (InClass C gTwo x ⟨gTwo,((v.append both).append (recorder diff)).append probe⟩ ↔ diff = true) ∧
        charge (((v.append both).append (recorder diff)).append probe) = keys ∧
        (diff = true → paid C hr x (((v.append both).append (recorder diff)).append probe)
          (readAt (finish diff (together t)))) := by
  intro x
  obtain ⟨a,c,d,e,f,g,h,i,j,_,_,p⟩ := launch C hc hr b
  obtain ⟨v,t,q,_,l,r,_⟩ := sixteen p (false,false) (false,false)
  refine ⟨a,c,d,e,f,g,h,i,j,p,v,t,q,l,r,bothPaid q,?_⟩
  intro diff
  have run := comparison q l r diff
  exact ⟨(neitherChosen q diff).2.2.2.1,run.1,run.2.2⟩

end Seeker.Hand234
