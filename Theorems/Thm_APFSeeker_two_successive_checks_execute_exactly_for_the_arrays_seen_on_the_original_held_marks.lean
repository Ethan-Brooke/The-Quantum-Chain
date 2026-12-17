/-
APF Foundation Ledger — private research, Seeker 246
name: APFSeeker_two_successive_checks_execute_exactly_for_the_arrays_seen_on_the_original_held_marks
title: The first two local tests accept just the actual proposed entries and keep the held interior
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33 Q4C, K4 row 2272, Seeker 231 and 245, records 196, 198 and 214.
statement: The first two local tests accept just the actual proposed entries and keep the held interior. Original world supplied. Comparisons on the declared cuts only.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_BeforeAndAfterTheSameTwoChecksAtAFixedCut

set_option autoImplicit false

namespace Seeker.Read246

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFMark.Inside (signZ)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord)
open APFSib.JointSheets
open Seeker.Sheet222 (joint)
open Seeker.Test231 (twice testWord checked finish nextCut lastCut)
open Seeker.Homes223 (toJ toN)

open Seeker.Knock132 (nativeCost heldAfter nativeRuns)

theorem readCost (A B : JointM) : charge (readPair A B) ⊆ keys := by
  rw [readPair,charge_append,charge_append,charge_append]
  exact Finset.union_subset (Finset.union_subset
    (Finset.union_subset (Test231.testCost A) (nativeCost 1)) (nativeCost 0)) (Test231.testCost B)

theorem readIff (A B : JointM) (s v : Room) (h : stable s) :
    Executes step (readPair A B) s v ↔ A = joint s.2 ∧ B = twice A ∧ v = finish A B s := by
  exact Test231.passAgain (.nil _) A B s s v rfl h

theorem edge (s : Room) (h : stable s) (A B : JointM)
    (a : A = joint s.2) (b : B = twice A) :
    stable (finish A B s) ∧ joint (finish A B s).2 = B ∧
    stable (nextCut A B s) ∧ joint (nextCut A B s).2 = knockSecond B := by
  obtain ⟨_,_,d,_,e⟩ := Test231.cutJoint A s h
  obtain ⟨_,_,ctx,f⟩ := Test231.interiors B (Test231.turned A s)
  have j : stable (finish A B s) := by
    unfold stable finish
    rw [ctx]
    exact d
  have p : joint (finish A B s).2 = B := by
    rw [finish,f,e,← a,b]
  exact ⟨j,p,heldAfter 1 _ j,(Sheet222.pairAction _ j).2.trans (congrArg knockSecond p)⟩

theorem serialCost (A B third V : JointM) : charge (series A B third V) ⊆ keys := by
  rw [series,charge_append,charge_append]
  exact Finset.union_subset (Finset.union_subset (readCost A B) (nativeCost 1)) (readCost third V)

theorem serialIff (A B third V : JointM) (s v : Room) (h : stable s) :
    Executes step (series A B third V) s v ↔
      A = joint s.2 ∧ B = twice A ∧ third = knockSecond B ∧ V = twice third ∧
      v = lastCut A B third V s := by
  rw [series,executes_append]
  constructor
  · rintro ⟨t,w,k⟩
    obtain ⟨y,i,j⟩ := (executes_append step _ _ _ _).mp w
    obtain ⟨a,b,rfl⟩ := (readIff A B s y h).mp i
    have atT : t = nextCut A B s :=
      (Pair083.reached83 _ j).symm.trans (Pair083.reached83 _ (nativeRuns 1 _))
    subst t
    obtain ⟨_,_,d,e⟩ := edge s h A B a b
    obtain ⟨u,p,l⟩ := (readIff third V _ v d).mp k
    exact ⟨a,b,u.trans e,p,l⟩
  · rintro ⟨a,b,u,p,rfl⟩
    obtain ⟨_,_,d,e⟩ := edge s h A B a b
    exact ⟨nextCut A B s,(executes_append step _ _ _ _).mpr
      ⟨_,(readIff A B s _ h).mpr ⟨a,b,rfl⟩,nativeRuns 1 _⟩,
      (readIff third V _ _ d).mpr ⟨u.trans e.symm,p,rfl⟩⟩

end Seeker.Read246
