/-
APF Foundation Ledger — private research, Seeker 231
name: APFSeeker_the_last_two_array_checks_follow_the_first_two_without_another_service
title: A second pair of exact offers follows the first after a single extra knock with no extra key
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 565, JointSheets, Seeker 132, 222 and 230A.
statement: A second pair of exact offers follows the first after a single extra knock with no extra key.
note: Private research. Supplied receiver where applicable. No general selection of the physical reading or count change.
-/
import Definitions.Def_APFSeeker_TheFourArrayWordAndItsCuts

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

theorem regroup (A B third V : JointM) :
    fourWord A B third V =
    (((((compareWord A B).append (nativeWord 1)).append (testWord third)).append
       (nativeWord 1)).append (nativeWord 0)).append (testWord V) := by
  simp only [fourWord,Word.append_assoc]

theorem fourCost (A B third V : JointM) (paid : charge (compareWord A B) = keys) :
    charge (fourWord A B third V) = keys ∧ ∀ ε, bill86 ε (fourWord A B third V) = 3 * ε := by
  have e : charge (fourWord A B third V) = keys := by
    rw [regroup,charge_append,charge_append,charge_append,charge_append,charge_append,
      paid,Finset.union_eq_left.mpr (nativeCost 1),Finset.union_eq_left.mpr (testCost third),
      Finset.union_eq_left.mpr (nativeCost 1),Finset.union_eq_left.mpr (nativeCost 0),
      Finset.union_eq_left.mpr (testCost V)]
  refine ⟨e,?_⟩
  intro ε
  change ε * calibration gTwo (charge (fourWord A B third V)) = 3 * ε
  rw [e,ServingMotion.exact_bill site,mul_comm]

theorem transfer (C : NNReal) (hr : Respects C) (A B : JointM) (s : Room)
    (met : satisfies C hr (finish A B s)) (h : ∀ i, held (context89 (finish A B s).2 i))
    (ok : joint (finish A B s).2 = B) :
    satisfies C hr (nextCut A B s) ∧ (∀ i, held (context89 (nextCut A B s).2 i)) ∧
    joint (nextCut A B s).2 = knockSecond B := by
  have correct : B = joint (turned A s).2 :=
    ok.symm.trans (interiors B (turned A s)).2.2.2
  have own (i : Fin 2) : value ((finish A B s).2.1 i) = true :=
    (answerExact B _ i).mpr correct
  exact ⟨keepTask C hr 1 _ own met,heldAfter 1 _ h,
    (pairAction _ h).2.trans (congrArg knockSecond ok)⟩

theorem passAgain (w : Word Fr gTwo gTwo) (A B : JointM) (x s v : Room)
    (pre : Executes step w x s) (h : ∀ i, held (context89 s.2 i)) :
    Executes step ((((w.append (testWord A)).append (nativeWord 1)).append (nativeWord 0)).append (testWord B)) x v ↔
      A = joint s.2 ∧ B = twice A ∧ v = finish A B s := by
  constructor
  · intro run
    obtain ⟨z,word,last⟩ := (executes_append step (((w.append (testWord A)).append (nativeWord 1)).append (nativeWord 0)) (testWord B) x v).mp run
    obtain ⟨y,word,first⟩ := (executes_append step ((w.append (testWord A)).append (nativeWord 1)) (nativeWord 0) x z).mp word
    obtain ⟨u,word,second⟩ := (executes_append step (w.append (testWord A)) (nativeWord 1) x y).mp word
    obtain ⟨t,e,readA⟩ := (executes_append step w (testWord A) x u).mp word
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
    apply (executes_append step (((w.append (testWord A)).append (nativeWord 1)).append (nativeWord 0)) (testWord B) x _).mpr
    refine ⟨turned A s,?_,b⟩
    apply (executes_append step ((w.append (testWord A)).append (nativeWord 1)) (nativeWord 0) x _).mpr
    refine ⟨middle A s,?_,nativeRuns 0 _⟩
    apply (executes_append step (w.append (testWord A)) (nativeWord 1) x _).mpr
    refine ⟨checked A s,?_,nativeRuns 1 _⟩
    exact (executes_append step w (testWord A) x _).mpr ⟨s,pre,a⟩

theorem lastIff (A B third V : JointM) (x s v : Room)
    (pre : Executes step (compareWord A B) x (finish A B s))
    (h : ∀ i, held (context89 (nextCut A B s).2 i))
    (u : joint (nextCut A B s).2 = knockSecond B) :
    Executes step (fourWord A B third V) x v ↔
      third = knockSecond B ∧ V = twice third ∧ v = lastCut A B third V s := by
  have reach : Executes step ((compareWord A B).append (nativeWord 1)) x (nextCut A B s) :=
    (executes_append step (compareWord A B) (nativeWord 1) x (nextCut A B s)).mpr
      ⟨finish A B s,pre,nativeRuns 1 (finish A B s)⟩
  rw [regroup,lastCut]
  rw [passAgain _ third V x (nextCut A B s) v reach h,u]

end Seeker.Test231
