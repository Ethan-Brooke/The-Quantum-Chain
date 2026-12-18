/-
APF Foundation Ledger — private research, Seeker 276
name: APFSeeker_a_complete_trial_with_the_same_parallel_answer_but_different_guard_domains
title: The same full service supports a parallel remake without the initial read and a real read when requested
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Choice273, Request274 and Prepare275.
statement: The same full service supports a parallel remake without the initial read and a real read when requested. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_local_protocol_may_skip_the_read_even_on_the_identical_positive_trial
import Definitions.Def_APFSeeker_TheLocalParallelProtocolsOnTheTwoModulators

set_option autoImplicit false

namespace Seeker.Before276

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
open Seeker.Witness271 (four slot back inlet carry crossed lower low)
open Seeker.Fork240 (hops joined both endRoom finish close takeSide after first singleTest
  test readBoth entry check pos keeps readIff firstRun keptTask notPair freeHops)
open Seeker.Home263 (start toStart)
open Seeker.Home263 (outputField)
open Seeker.Raw267 (reference)
open Seeker.Contact272 (front atFirst atSecond checkTwo firstDone)
open Seeker.Choice273 (parallelRead parallelMake parallelTest parallelKey backHome returnFlight)
open APFPaper6.TwoWays (Joint2)
open Seeker.FieldLap130 (lap afterLap)
open Seeker.TickOrbit101 (tick clock)
open Seeker.Witness271 (atGate selected stamp)
open Seeker.Request274 (base packet secondLow secondCarry secondCross liftWay pickup seedWord
  planted bit paid approach response target request)
open Seeker.Match128 (six)
open Seeker.RingTest (D)
open Seeker.Home263 (lapOne)
open TwoWaysGrid (madeFirstF pairOpen)
open Seeker.Prepare275 (reads uses requiresOld finishAt trial bill historyAt gap respects
  identical early late criterion reunite)
open Seeker.Prepare275 (amount full final)

theorem useOf (r : Bool) :
    address ∈ supportOf gTwo (chosen r) parallelSide ∧
    ∀ (d : Dist gTwo) (s : Set (Rec gTwo)),
      usesActual gTwo (chosen r) d s ↔ usesActual gTwo (chosen false) d s := by
  have held (b : Bool) : maint gTwo (chosen b) = ↑localSet :=
    congrArg (fun a : Finset (Rec gTwo) => (a : Set (Rec gTwo))) (spent b)
  constructor
  · refine ⟨?_,Or.inl ⟨Sum.inr (site,true),rfl,rfl⟩⟩
    rw [held]
    exact Finset.mem_insert_self ..
  · intro d s
    simp only [usesActual,supportOf,held]

theorem named (C : NNReal) (hc : 1 ≤ C) (m : Memory) (q r : Bool) :
    let hr := respects C hc
    let x := Prepare275.next m q
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    InClass C gTwo x sameWord.val ∧
    step gTwo gTwo (TurnWriter.writer site) (six x) (written x) ∧
    history C hr x Coupling.trial (finishAt m q) keys 3 ∧
    history C hr (src m) (trial m q) (finishAt m q) (bill q) (amount q) ∧
    Executes step (arrival m q) (src m) (incoming m q) ∧
    (incoming m q).1.1 parallelKey = q ∧
    runs parallelMake (incoming m q) ∧
    (⟨gTwo,contact r⟩ : WordFrom Fr gTwo) ∈ protocols gTwo ∧
    address ∈ supportOf gTwo (chosen r) parallelSide ∧
    (requiresOld (contact r) ↔ r = true) ∧
    (InClass C gTwo (src m) ⟨gTwo,receipt m q r⟩ ↔
      (r = false ∨ q = true) ∧ 5 ≤ cap C gTwo) ∧
    (r = false ∨ q = true → history C hr (src m) (receipt m q r) (result m) (paid true) 5) := by
  intro hr x
  obtain ⟨a,b,c,d,e,f,g⟩ := Prepare275.named C hc m q
  obtain ⟨l,k,h,_⟩ := arrived C hc m q
  exact ⟨a,b,c,d,f,e,g,l,k,h,protocol r,(useOf r).1,required r,paidIff C hc m q r,
    job C hc m q r⟩

theorem noMandate (C : NNReal) (hc : 1 ≤ C) (m : Memory) (room : 5 ≤ cap C gTwo) :
    ∃ r, InClass C gTwo (src m) ⟨gTwo,receipt m true r⟩ ∧
      history C (respects C hc) (src m) (receipt m true r) (result m) (paid true) 5 ∧
      address ∈ supportOf gTwo (chosen r) parallelSide ∧
      remakes (contact r) ∧ ¬requiresOld (contact r) ∧
      InClass C gTwo (src m) ⟨gTwo,receipt m false r⟩ ∧
      ¬ InClass C gTwo (src m) ⟨gTwo,receipt m false true⟩ := by
  refine ⟨false,(paidIff C hc m true false).mpr ⟨Or.inl rfl,room⟩,
    job C hc m true false (Or.inl rfl),(useOf false).1,Or.inl rfl,
    fun e => Bool.false_ne_true ((required false).mp e),
    (paidIff C hc m false false).mpr ⟨Or.inl rfl,room⟩,?_⟩
  rw [paidIff C hc]
  simp

end Seeker.Before276
