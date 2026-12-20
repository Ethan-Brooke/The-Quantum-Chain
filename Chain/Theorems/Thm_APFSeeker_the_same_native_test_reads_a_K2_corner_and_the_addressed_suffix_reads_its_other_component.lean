/-
APF Foundation Ledger — private research, Seeker 232
name: APFSeeker_the_same_native_test_reads_a_K2_corner_and_the_addressed_suffix_reads_its_other_component
title: The original symmetric guard and its common addressed future test both parts of a K2 corner at the same price
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 568, Auditor 206, Seeker 132, 222 and 231A.
statement: The original symmetric guard and its common addressed future test both parts of a K2 corner at the same price.
note: Supplied receiver and separate algebra. No adoption of a physical copy identification or new premise.
-/
import Theorems.Thm_APFSeeker_one_unchanged_serving_process_reaches_both_exchange_related_cuts_with_a_common_paid_separator
import Definitions.Def_APFSib_K2ReadoutTwoEndedScoresOnTheRingWordsAWalkBackOfARunAndAStateAtANumber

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

open APFSib.K2Readout

theorem realCorner (s : Room) :
    state (toCN (num s.2)) (Matrix.single 0 1 1) = (dot (joint s.2) : ℝ) := by
  simp [state,twoEnded,Matrix.mulVec,dotProduct,Fin.sum_univ_two,toCN,dot,joint,pairM]

theorem nextCorner (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    state (toCN (num s.2)) (Matrix.single 0 1 (-Complex.I)) =
      (dot (joint (after 0 s).2) : ℝ) := by
  have e : joint (after 0 s).2 = knockFirst (joint s.2) := (pairAction _ h).1
  rw [e]
  simp [state,twoEnded,Matrix.mulVec,dotProduct,Fin.sum_univ_two,toCN,dot,joint,pairM,
    knockFirst]
  ring

theorem reads (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    ((∃ v, Executes step probe s v) ↔
      0 ≤ state (toCN (num s.2)) (Matrix.single 0 1 1)) ∧
    ((∃ v, Executes step ((nativeWord 0).append probe) s v) ↔
      0 ≤ state (toCN (num s.2)) (Matrix.single 0 1 (-Complex.I))) := by
  have basic (y : Room) : (∃ v, Executes step probe y v) ↔ 0 ≤ (dot (joint y.2) : ℝ) := by
    norm_cast
    exact ⟨fun ⟨v,e⟩ => ((runsIff y v).mp e).1,
      fun yes => ⟨_,(runsIff y _).mpr ⟨yes,rfl⟩⟩⟩
  rw [realCorner,nextCorner s h,← basic,← basic]
  refine ⟨Iff.rfl,?_⟩
  constructor
  · rintro ⟨v,e⟩
    obtain ⟨t,n,r⟩ := (executes_append step (nativeWord 0) probe s v).mp e
    have eq : t = after 0 s :=
      (Pair083.reached83 _ n).symm.trans (Pair083.reached83 _ (nativeRuns 0 _))
    subst t
    exact ⟨v,r⟩
  · rintro ⟨v,e⟩
    exact ⟨v,(executes_append step (nativeWord 0) probe s v).mpr ⟨_,nativeRuns 0 _,e⟩⟩

theorem actualK2 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := start site b named83
    let s := afterService89 named83
    let u := (nativeWord 0).append probe
    let K := fun k => state (toCN (num (earlyRoom s k).2))
    K 0 (Matrix.single 0 1 1) = 0 ∧ K 1 (Matrix.single 0 1 1) = 0 ∧
    K 0 (Matrix.single 0 1 (-Complex.I)) = -2 ∧ K 1 (Matrix.single 0 1 (-Complex.I)) = 2 ∧
    K 0 ≠ K 1 ∧
    (∀ k, paid C hr x (early k) (earlyRoom s k) ∧
      (InClass C gTwo x ⟨gTwo,(early k).append u⟩ ↔ 0 ≤ K k (Matrix.single 0 1 (-Complex.I)))) ∧
    paid C hr x (finalWord 1) (readAt (lateRoom s 1)) := by
  intro x s u K
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,p⟩ := launch C hc hr b
  obtain ⟨_,a,d,v,w,_⟩ := cuts s p.2.2.1.2.2
  have r (k) := (route p k).2.2.1
  have f (k) : K k (Matrix.single 0 1 (-Complex.I)) = (dot (joint (lateRoom s k).2) : ℝ) :=
    nextCorner (earlyRoom s k) (r k).2.2.1.2.2
  have n0 : K 0 (Matrix.single 0 1 (-Complex.I)) = -2 := by
    rw [f,v]
    norm_num
  have n1 : K 1 (Matrix.single 0 1 (-Complex.I)) = 2 := by
    rw [f,w]
    norm_num
  refine ⟨?_,?_,n0,n1,?_,?_,(route p 1).2.2.2.2.2.2 rfl⟩
  · unfold K
    rw [realCorner,a,Int.cast_zero]
  · unfold K
    rw [realCorner,d,Int.cast_zero]
  · intro eq
    rw [eq,n1] at n0
    norm_num at n0
  · intro k
    have e := (reads (earlyRoom s k) (r k).2.2.1.2.2).2
    obtain ⟨m,n,_⟩ := sameFuture p k
    exact ⟨r k,m.trans (n.symm.trans e)⟩

end Seeker.Self232
