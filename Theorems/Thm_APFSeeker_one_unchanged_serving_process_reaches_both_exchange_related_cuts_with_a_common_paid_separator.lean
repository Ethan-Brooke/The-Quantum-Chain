/-
APF Foundation Ledger — private research, Seeker 232
name: APFSeeker_one_unchanged_serving_process_reaches_both_exchange_related_cuts_with_a_common_paid_separator
title: One served receiver admits both first reads at three epsilon and separates them by the same paid future
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 568, Auditor 206, Seeker 132, 222 and 231A.
statement: One served receiver admits both first reads at three epsilon and separates them by the same paid future.
note: Supplied receiver and separate algebra. No adoption of a physical copy identification or new premise.
-/
import Theorems.Thm_APFSeeker_the_same_symmetric_offer_cannot_see_a_swap_until_an_address_is_used_again
import Theorems.Thm_APFSeeker_a_prefix_with_the_entire_paid_union_survives_the_copy_turn_and_matching_offer

set_option autoImplicit false

namespace Seeker.Self232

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

theorem launch (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := start site b named83
    let s := afterService89 named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ InClass C gTwo x sameWord.val ∧
    Executes step Coupling.trial x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    satisfies C hr (flatFinish named83) ∧
    Executes step Load084.sweep84 (flatFinish named83) s ∧ charge Load084.sweep84 = ∅ ∧
    paid C hr x serveThenSettle89 s := by
  intro x s
  obtain ⟨owner,mem,word,ad,run,_,_,write,_,carrier,keep,full,sweep,free,
    pre,eligible,price,_,task,_,h⟩ := Domain089.namedFirst89 C hc hr b
  have capOK := eligible.2
  change calibration gTwo (charge serveThenSettle89) ≤ cap C gTwo at capOK
  rw [price] at capOK
  exact ⟨owner,mem,word,ad,run,write,carrier,keep,full,sweep,free,
    certify C hr x _ s pre ⟨task,ownAtSettlement named83,h⟩ price capOK⟩

theorem route {C : NNReal} {hr : Respects C} {x s : Room}
    (p : paid C hr x serveThenSettle89 s) (k : Fin 2) :
    paid C hr x ready (twins s) ∧ paid C hr x (side k) (spun s k) ∧
    paid C hr x (early k) (earlyRoom s k) ∧ paid C hr x (late k) (lateRoom s k) ∧
    (InClass C gTwo x ⟨gTwo,finalWord k⟩ ↔ k = 1) ∧ charge (finalWord k) = keys ∧
    (k = 1 → paid C hr x (finalWord k) (readAt (lateRoom s k))) := by
  obtain ⟨yes,test⟩ := yesThen s p.2.2.1.2.2 k
  have a := copyPaid p
  have b := turnPaid a k
  have c := readPaid b yes
  have d := turnPaid c 0
  obtain ⟨iff,cost⟩ := permission d
  exact ⟨a,b,c,d,iff.trans test,cost,fun ok => readPaid d (test.mpr ok)⟩

/-- One literal post-read word, charged from the original launch on both paths. -/
theorem sameFuture {C : NNReal} {hr : Respects C} {x s : Room}
    (p : paid C hr x serveThenSettle89 s) (k : Fin 2) :
    let u := (nativeWord 0).append probe
    (InClass C gTwo x ⟨gTwo,(early k).append u⟩ ↔ k = 1) ∧
    ((∃ v, Executes step u (earlyRoom s k) v) ↔ k = 1) ∧
    keys ∪ charge u = keys := by
  intro u
  obtain ⟨_,_,ep,_,_,_,_⟩ := route p k
  have cost : keys ∪ charge u = keys := by
    unfold u
    rw [charge_append]
    exact Finset.union_eq_left.mpr (Finset.union_subset (nativeCost 0) probeCosts.2)
  have iff : (∃ v, Executes step u (earlyRoom s k) v) ↔ k = 1 := by
    have tst := (yesThen s p.2.2.1.2.2 k).2
    constructor
    · rintro ⟨v,e⟩
      obtain ⟨z,en,et⟩ := (executes_append step (nativeWord 0) probe (earlyRoom s k) v).mp e
      have eq : z = lateRoom s k :=
        (Pair083.reached83 _ en).symm.trans (Pair083.reached83 _ (nativeRuns 0 _))
      subst z
      exact tst.mp ((runsIff _ _).mp et).1
    · intro ok
      exact ⟨readAt (lateRoom s k),(executes_append step (nativeWord 0) probe _ _).mpr
        ⟨lateRoom s k,nativeRuns 0 _,(runsIff _ _).mpr ⟨tst.mpr ok,rfl⟩⟩⟩
  have capOK := ep.2.1.2
  change calibration gTwo (charge (early k)) ≤ cap C gTwo at capOK
  rw [ep.2.2.2.1] at capOK
  refine ⟨?_,iff,cost⟩
  rw [ep.2.2.2.2.2 u,cost]
  exact (and_iff_left capOK).trans iff

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := start site b named83
    let s := afterService89 named83
    let u := (nativeWord 0).append probe
    let a := joint (earlyRoom s 0).2
    let d := joint (earlyRoom s 1).2
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ InClass C gTwo x sameWord.val ∧
    Executes step Coupling.trial x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    satisfies C hr (flatFinish named83) ∧
    Executes step Load084.sweep84 (flatFinish named83) s ∧ charge Load084.sweep84 = ∅ ∧
    paid C hr x serveThenSettle89 s ∧ paid C hr x ready (twins s) ∧
    joint (twins s).2 = pairM (num s.2 0) (num s.2 0) ∧
    a.transpose = d ∧ dot a = 0 ∧ dot d = 0 ∧ productReading a = productReading d ∧
    productReading (joint (lateRoom s 0).2) = productReading (joint (lateRoom s 1).2) ∧
    dot (joint (lateRoom s 0).2) = -2 ∧ dot (joint (lateRoom s 1).2) = 2 ∧
    (∀ k, paid C hr x (side k) (spun s k) ∧
      paid C hr x (early k) (earlyRoom s k) ∧ paid C hr x (late k) (lateRoom s k) ∧
      (InClass C gTwo x ⟨gTwo,(early k).append u⟩ ↔ k = 1) ∧
      ((∃ v, Executes step u (earlyRoom s k) v) ↔ k = 1) ∧
      keys ∪ charge u = keys) ∧
    ¬ InClass C gTwo x ⟨gTwo,finalWord 0⟩ ∧
    paid C hr x (finalWord 1) (readAt (lateRoom s 1)) := by
  intro x s u a d
  obtain ⟨owner,mem,word,ad,run,write,carrier,keep,full,sweep,free,p⟩ := launch C hc hr b
  obtain ⟨swap,ea,ed,fa,fd,pr,pr'⟩ := cuts s p.2.2.1.2.2
  have last := (route p 1).2.2.2.2.2.2 rfl
  have blocked := mt (route p 0).2.2.2.2.1.mp (by decide : ¬ (0 : Fin 2) = 1)
  refine ⟨owner,mem,word,ad,run,write,carrier,keep,full,sweep,free,p,copyPaid p,
    selfPair s,swap,ea,ed,pr,pr',fa,fd,?_,blocked,last⟩
  intro k
  obtain ⟨_,t,e,l,_⟩ := route p k
  exact ⟨t,e,l,sameFuture p k⟩

end Seeker.Self232
