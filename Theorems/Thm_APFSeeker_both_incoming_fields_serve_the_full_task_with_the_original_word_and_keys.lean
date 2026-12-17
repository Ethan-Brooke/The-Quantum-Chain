/-
APF Foundation Ledger — private research, Seeker 243
name: APFSeeker_both_incoming_fields_serve_the_full_task_with_the_original_word_and_keys
title: Both fields serve with three keys and only the matched one returns the designated writer class
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Knock132 and Seeker 242.
statement: Both fields serve with three keys and only the matched one returns the designated writer class. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_reflection_already_pairs_the_incoming_fields_before_the_focusing_lap

set_option autoImplicit false

namespace Seeker.Raw243

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242

theorem service (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i j : Bool) :
    let x := focused i j
    InClass C gTwo x sameWord.val ∧ history C hr x Coupling.trial (ready x) keys 3 ∧
    step gTwo gTwo (TurnWriter.writer site) (Match128.six x) (written x) ∧
    (Return.cls C (written x) = (alignTwo C hr site).carrier ↔ i = j) := by
  intro x
  have loc : x.1.2 = onlyAtJ site site (CornerScalar.joint (8,0) (factors i j)) :=
    (CornerScalar.localized (8,0) site site (factors i j)).symm
  have go : runs (TurnWriter.writer site) (Match128.six x) := by
    apply (opens x _ loc).mpr
    cases i <;> cases j <;> simp [CornerScalar.joint,CornerScalar.num,factors,pairOf,TwoWays.cmul]
  obtain ⟨a,h,t⟩ := fullRun C hc hr x go
  exact ⟨a,h,t,fun r => (launchClass C hc hr i j).mp ⟨a,h,t,r⟩,
    fun r => ((launchClass C hc hr i j).mpr r).2.2.2⟩

theorem includingPrefix (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i j : Bool)
    (p : Word Fr gTwo gTwo) (e : Executes step p (earlier i j) (focused i j))
    (sub : charge p ⊆ keys) :
    InClass C gTwo (earlier i j) ⟨gTwo,p.append Coupling.trial⟩ ∧
    history C hr (earlier i j) (p.append Coupling.trial) (ready (focused i j)) keys 3 := by
  have tail := (service C hc hr i j).2.1
  have ex : Executes step (p.append Coupling.trial) (earlier i j) (ready (focused i j)) :=
    (executes_append step _ _ _ _).mpr ⟨_,e,tail.1⟩
  have paid : charge (p.append Coupling.trial) = keys := by
    rw [charge_append,tail.2.2.1,Finset.union_eq_right.mpr sub]
  have price := Relative225.price C _ _ _ ex keys paid 3 basic
  exact ⟨price.2.1.mpr (capacity C hc),ex,tail.2.1,paid,price⟩

theorem direct (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i j : Bool) :
    let w := (FieldLap130.lap false).append Coupling.trial
    InClass C gTwo (earlier i j) ⟨gTwo,w⟩ ∧
    history C hr (earlier i j) w (ready (focused i j)) keys 3 := by
  obtain ⟨c,e,_⟩ := focus C (cross i j)
  exact includingPrefix C hc hr i j _ e (by rw [c]; exact Finset.empty_subset _)

end Seeker.Raw243
