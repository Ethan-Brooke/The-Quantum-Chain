/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_both_reusing_choices_keep_the_full_task_and_four_key_history
title: Either first contact can close with the task and the same four keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: Either first contact can close with the task and the same four keys. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheReachedChoiceAndCompletedObservations

set_option autoImplicit false

namespace Seeker.Choice273

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open APFOne.FieldContinuation (Tree answer terminal)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four five slot atGate matched)
open Seeker.Fork240 (hops joined both endRoom finish close takeSide after first singleTest
  test readBoth entry check pos keeps readIff firstRun keptTask notPair freeHops)
open Seeker.Witness271 (back inlet serves bothOrders)
open Seeker.Home263 (outputField)
open Seeker.Raw267 (reference)
open Seeker.Contact272 (completed reached front atFirst atSecond checkTwo contacts firstDone)

theorem frontBill (again : Bool) : charge (front again) = {Fork240.key true false} := by
  cases again <;>
    simp [front,singleTest,takeSide,check,Word.single,charge,keptByFragments,
      keptFrag,TiedGrid.kf,inlE,Fork240.key,entry]

theorem either (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (e again : Bool) :
    Executes step (front again) (cut m e) (atFirst (cut m e) again) ∧
    agree (atFirst (cut m e) again) (cut m e) ∧
    history C hr (src m) (stop m e again) (closed m e again) four 4 := by
  obtain ⟨lit,_,go,_⟩ := contacts C hc hr m e
  obtain ⟨run,_,bk,marks⟩ := firstDone (cut m e) again lit go
  have a := bothOrders C hc hr m e
  have en : Executes step (stop m e again) (src m) (closed m e again) := by
    refine (executes_append step _ _ _ _).mpr ⟨_,a.1,?_⟩
    exact (executes_append step _ _ _ _).mpr
      ⟨_,(executes_append step _ _ _ _).mpr ⟨_,(freeHops _).2.2.2.2.1,run⟩,(finish _).1⟩
  have paid : charge (stop m e again) = four := by
    rw [stop,charge_append,a.2.2.1,charge_append,(finish Fork240.here).2,
      Finset.union_empty,charge_append,(freeHops (ready (atGate m e))).2.2.2.2.2,
      Finset.empty_union,frontBill]
    exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..))
  have task : satisfies C hr (closed m e again) := by
    apply keptTask C hr _ _ a.2.1
    · exact congrFun bk (TiedGrid.pairRec (0,0) site false)
    · exact marks
  exact ⟨run,⟨bk,marks⟩,en,task,paid,
    Relative225.price C _ _ _ en _ paid 4 Witness271.amounts.1⟩

end Seeker.Choice273
