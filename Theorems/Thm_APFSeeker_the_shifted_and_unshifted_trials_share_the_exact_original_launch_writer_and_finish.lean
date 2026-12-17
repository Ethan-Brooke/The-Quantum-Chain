/-
APF Foundation Ledger — private research, Seeker 244
name: APFSeeker_the_shifted_and_unshifted_trials_share_the_exact_original_launch_writer_and_finish
title: Both comparison histories have the same original service and whole spent three-key union
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242 and Raw243.
statement: Both comparison histories have the same original service and whole spent three-key union. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_shifted_two_knock_window_runs_on_the_original_trial_and_keeps_the_same_grid

set_option autoImplicit false

namespace Seeker.Loader244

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
open Seeker.Fork240 Seeker.Source241 Seeker.Source242 Seeker.Raw243
open APFPaper6.MarkWorld (SideOpen relay)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFPaper6.TwoWaysGrid (swapJ openSecondAt madeF madePairF)
open APFOne.CornerScalar (field joint num)
open Seeker.Coupling (height)

open Seeker.Knock132 (afterMem)

theorem shiftLaunch (C : NNReal) (u : Joint2) :
    let s := prior (initial u)
    Executes step shiftLead s (CornerScalar.state (8,0) (initial u)) ∧ charge shiftLead ⊆ keys := by
  intro s
  obtain ⟨r,p⟩ := restoreShift s rfl
  obtain ⟨c,f,_⟩ := focus C (initial u)
  refine ⟨(executes_append step (shifted.append reset) (FieldLap130.lap false) _ _).mpr
    ⟨s,r,f⟩,?_⟩
  rw [shiftLead,charge_append,c,Finset.union_empty]
  exact p

theorem full (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x y : Room)
    (w : Word Fr gTwo gTwo) (a : Executes step w x y) (c : charge w ⊆ keys)
    (hit : reaches C hr y) :
    InClass C gTwo x ⟨gTwo,w.append Coupling.trial⟩ ∧
    history C hr x (w.append Coupling.trial) (ready y) keys 3 := by
  have ex : Executes step (w.append Coupling.trial) x (ready y) :=
    (executes_append step _ _ _ _).mpr ⟨y,a,hit.2.1.1⟩
  have chargeEq : charge (w.append Coupling.trial) = keys := by
    rw [charge_append,hit.2.1.2.2.1,Finset.union_eq_right.mpr c]
  have price := Relative225.price C _ _ _ ex keys chargeEq 3 basic
  exact ⟨price.2.1.mpr (capacity C hc),ex,hit.2.1.2.1,chargeEq,price⟩

theorem named244 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    let w := (rejoin 0).append Coupling.trial
    let v := shiftLead.append Coupling.trial
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    Executes step (rejoin 0) prepared launchRoom ∧ Executes step shiftLead prepared launchRoom ∧
    reaches C hr launchRoom ∧ InClass C gTwo prepared ⟨gTwo,w⟩ ∧
    history C hr prepared w (ready launchRoom) keys 3 ∧ InClass C gTwo prepared ⟨gTwo,v⟩ ∧
    history C hr prepared v (ready launchRoom) keys 3 := by
  intro w v
  have first := selfConsistent C hc hr 0
  obtain ⟨member,proto,wid,_,_,_,a,hit,i,f⟩ := first
  obtain ⟨b,c⟩ := shiftLaunch C (demand baseMemory)
  exact ⟨member,proto,wid,a,b,hit,i,f,full C hc hr prepared launchRoom shiftLead b c hit⟩

end Seeker.Loader244
