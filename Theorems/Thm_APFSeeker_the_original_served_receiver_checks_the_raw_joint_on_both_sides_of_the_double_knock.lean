/-
APF Foundation Ledger — private research, Seeker 231
name: APFSeeker_the_original_served_receiver_checks_the_raw_joint_on_both_sides_of_the_double_knock
title: One served word verifies both arrays around two native knocks and preserves the full task on success
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 565, JointSheets, Seeker 132, 222 and 230A.
statement: One served word verifies both arrays around two native knocks and preserves the full task on success.
note: Private research. Supplied receiver where applicable. No general selection of the physical reading or count change.
-/
import Theorems.Thm_APFSeeker_a_single_native_offer_checks_every_entry_and_keeps_the_two_interiors

set_option autoImplicit false

namespace Seeker.Test231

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

theorem cutJoint (A : JointM) (s : Room) (heldS : ∀ i, held (context89 s.2 i)) :
    (∀ i, held (context89 (checked A s).2 i)) ∧
    (∀ i, held (context89 (middle A s).2 i)) ∧
    (∀ i, held (context89 (turned A s).2 i)) ∧
    joint (middle A s).2 = knockSecond (joint s.2) ∧
    joint (turned A s).2 = twice (joint s.2) := by
  obtain ⟨_,_,ctx,root⟩ := interiors A s
  have h : ∀ i, held (context89 (checked A s).2 i) := by rw [ctx]; exact heldS
  have j := heldAfter 1 _ h
  have e : joint (middle A s).2 = knockSecond (joint s.2) :=
    (pairAction _ h).2.trans (congrArg knockSecond root)
  exact ⟨h,j,heldAfter 0 _ j,e,(pairAction _ j).1.trans (congrArg knockFirst e)⟩

theorem cost (A B : JointM) (price : charge serveThenSettle89 = keys) :
    charge (compareWord A B) = keys ∧ ∀ ε, bill86 ε (compareWord A B) = 3 * ε := by
  have e : charge (compareWord A B) = keys := by
    rw [compareWord,both,one,startCheck,charge_append,charge_append,charge_append,charge_append,
      price,Finset.union_eq_left.mpr (testCost A),Finset.union_eq_left.mpr (nativeCost 1),
      Finset.union_eq_left.mpr (nativeCost 0),Finset.union_eq_left.mpr (testCost B)]
  refine ⟨e,?_⟩
  intro ε
  change ε * calibration gTwo (charge (compareWord A B)) = 3 * ε
  rw [e,ServingMotion.exact_bill site,mul_comm]

theorem pathIff (A B : JointM) (x s v : Room)
    (pre : Executes step serveThenSettle89 x s) (h : ∀ i, held (context89 s.2 i)) :
    Executes step (compareWord A B) x v ↔
      A = joint s.2 ∧ B = twice A ∧ v = finish A B s := by
  constructor
  · intro run
    obtain ⟨z,word,last⟩ := (executes_append step (both A) (testWord B) x v).mp run
    obtain ⟨y,word,first⟩ := (executes_append step (one A) (nativeWord 0) x z).mp word
    obtain ⟨u,word,second⟩ := (executes_append step (startCheck A) (nativeWord 1) x y).mp word
    obtain ⟨t,e,readA⟩ := (executes_append step serveThenSettle89 (testWord A) x u).mp word
    have ht := (Pair083.reached83 _ e).symm.trans (Pair083.reached83 _ pre)
    subst t
    obtain ⟨ok,hu⟩ := (offerIff A s u).mp readA
    subst u
    have hy : y = middle A s :=
      (Pair083.reached83 _ second).symm.trans (Pair083.reached83 _ (nativeRuns 1 _))
    subst y
    have hz : z = turned A s :=
      (Pair083.reached83 _ first).symm.trans (Pair083.reached83 _ (nativeRuns 0 _))
    subst z
    obtain ⟨okB,hv⟩ := (offerIff B (turned A s) v).mp last
    exact ⟨ok,okB.trans ((cutJoint A s h).2.2.2.2.trans (congrArg twice ok.symm)),hv⟩
  · rintro ⟨ok,okB,rfl⟩
    have a := (offerIff A s (checked A s)).mpr ⟨ok,rfl⟩
    have b := (offerIff B (turned A s) (finish A B s)).mpr
      ⟨okB.trans ((congrArg twice ok).trans (cutJoint A s h).2.2.2.2.symm),rfl⟩
    apply (executes_append step (both A) (testWord B) x _).mpr
    refine ⟨turned A s,?_,b⟩
    apply (executes_append step (one A) (nativeWord 0) x _).mpr
    refine ⟨middle A s,?_,nativeRuns 0 _⟩
    apply (executes_append step (startCheck A) (nativeWord 1) x _).mpr
    refine ⟨checked A s,?_,nativeRuns 1 _⟩
    exact (executes_append step serveThenSettle89 (testWord A) x _).mpr ⟨s,pre,a⟩

theorem taskThrough (C : NNReal) (hr : Respects C) (s : Room) (A B : JointM)
    (task : satisfies C hr s) (h : ∀ i, held (context89 s.2 i))
    (a : A = joint s.2) (b : B = twice A) :
    satisfies C hr (checked A s) ∧ satisfies C hr (middle A s) ∧
    satisfies C hr (turned A s) ∧ satisfies C hr (finish A B s) ∧
    (finish A B s).1 = s.1 ∧ (∀ i, held (context89 (finish A B s).2 i)) ∧
    joint (finish A B s).2 = B := by
  obtain ⟨_,_,hT,_,turn⟩ := cutJoint A s h
  have ok : B = joint (turned A s).2 := b.trans ((congrArg twice a).trans turn.symm)
  have own (i : Fin 2) := (answerExact A s i).mpr a
  have t : satisfies C hr (checked A s) := taskWith C hr s _ task own
  have mid := keepTask C hr 1 _ own t
  have midOwn (i : Fin 2) : value ((middle A s).2.1 i) = true := by
    have e : (middle A s).2.1 = (checked A s).2.1 :=
      (APFSib.OriginalReEntry.each_knock_keeps_the_own_cells _).2
    rw [e]
    exact own i
  have td := keepTask C hr 0 (middle A s) midOwn mid
  have back (i : Fin 2) := (answerExact B (turned A s) i).mpr ok
  obtain ⟨_,_,ctx,j⟩ := interiors B (turned A s)
  refine ⟨t,mid,td,taskWith C hr (turned A s) _ td back,rfl,?_,j.trans ok.symm⟩
  rw [finish,ctx]
  exact hT

end Seeker.Test231
