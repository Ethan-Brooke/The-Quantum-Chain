/-
APF Foundation Ledger — private research, Seeker 233
name: APFSeeker_the_same_served_room_exhibits_both_the_paid_joint_record_and_the_fixed_word_obstruction
title: The original writer and full task support operational loss of both members with a surviving joint answer and distinct raw forms
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 569, K4 row 2272 and Seeker 232.
statement: The original writer and full task support operational loss of both members with a surviving joint answer and distinct raw forms.
note: Supplied receiver and separate algebra. No adoption of a physical copy identification or new premise.
-/
import Theorems.Thm_APFSeeker_one_fixed_word_cannot_merge_both_addressed_turns_and_separate_the_idle_case
import Theorems.Thm_APFSeeker_after_one_fixed_wire_the_whole_paid_future_classifies_exactly_the_joint_product

set_option autoImplicit false

namespace Seeker.Keep233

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

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232

theorem storeExec (s : Room) : Executes step (storeWord none) s (stored none s) :=
  ⟨_,⟨trivial,rfl⟩,rfl⟩

theorem storedReading (s : Room) : reading (stored none s) = reading s :=
  (content _ _ (forms none s).2).2.trans (correct s)

theorem rawDiff (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    stored none (after 0 s) ≠ stored none (after 1 s) :=
  impossible s h (storeWord none) (stored none (after 0 s)) (stored none (after 1 s))
    (stored none s) (storeExec _) (storeExec _) (storeExec _) reading (storedReading _) (storedReading _)

theorem twoTurns {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) :
    (∀ j, paid C hr x ((w.append (nativeWord j)).append (storeWord none))
      (stored none (after j s))) ∧
    (∀ (k : Ctx) (u : Word Fr gTwo k),
      InClass C gTwo x ⟨k,((w.append (nativeWord 0)).append (storeWord none)).append u⟩ ↔
      InClass C gTwo x ⟨k,((w.append (nativeWord 1)).append (storeWord none)).append u⟩) ∧
    stored none (after 0 s) ≠ stored none (after 1 s) := by
  have h := p.2.2.1.2.2
  have e := (equalTurns s h).1
  exact ⟨fun j => (fixedPaid (turnPaid p j)).1,
    (quotient (turnPaid p 0) (turnPaid p 1) rfl).mpr e,rawDiff s h⟩

/-- Read the paid prefix at the original start. -/
theorem named233 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    paid C hr (start site b named83) serveThenSettle89 (afterService89 named83) :=
  (launch C hc hr b).2.2.2.2.2.2.2.2.2.2.2

theorem sameOffer {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) :
    ∃ (u : Signs) (z : Room), reading z = reading (after 0 s) ∧
      paid C hr x ((w.append (nativeWord 0)).append (offer u)) z ∧
      paid C hr x ((w.append (nativeWord 1)).append (offer u)) z ∧
      ¬ InClass C gTwo x ⟨gTwo,w.append (offer u)⟩ := by
  have e := equalTurns s p.2.2.1.2.2
  have a := (uniqueOffer (turnPaid p 0)).2
  have b := (uniqueOffer (turnPaid p 1)).2
  have g : (after 0 s).1 = (after 1 s).1 := rfl
  have h := (exactRoom _ _ g).mpr e.1
  have d := (codes _ _).mpr e.1
  refine ⟨code (after 0 s),stored (some (code (after 0 s))) (after 0 s),a.2,a.1,?_,?_⟩
  · rw [h,d]
    exact b.1
  · intro ok
    exact e.2.1 (((offered p _).1.mp ok).trans (correct _))

theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := start site b named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ InClass C gTwo x sameWord.val ∧
    Executes step Coupling.trial x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    satisfies C hr (flatFinish named83) ∧
    ∃ s, Executes step Load084.sweep84 (flatFinish named83) s ∧ charge Load084.sweep84 = ∅ ∧
      paid C hr x serveThenSettle89 s ∧
      (∀ j, paid C hr x ((serveThenSettle89.append (nativeWord j)).append (storeWord none))
        (stored none (after j s))) ∧
      (∀ (k : Ctx) (u : Word Fr gTwo k),
        InClass C gTwo x ⟨k,((serveThenSettle89.append (nativeWord 0)).append (storeWord none)).append u⟩ ↔
        InClass C gTwo x ⟨k,((serveThenSettle89.append (nativeWord 1)).append (storeWord none)).append u⟩) ∧
      stored none (after 0 s) ≠ stored none (after 1 s) := by
  intro x
  obtain ⟨a,c,d,e,f,g,h,i,j,k,l,p⟩ := launch C hc hr b
  exact ⟨a,c,d,e,f,g,h,i,j,afterService89 named83,k,l,p,twoTurns p⟩

end Seeker.Keep233
