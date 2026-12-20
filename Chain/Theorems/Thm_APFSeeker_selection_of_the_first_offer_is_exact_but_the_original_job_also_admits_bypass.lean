/-
APF Foundation Ledger — private research, Seeker 275
name: APFSeeker_selection_of_the_first_offer_is_exact_but_the_original_job_also_admits_bypass
title: The original task is served with the selected filter and either home pickup
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272, Choice273 and Request274.
statement: The original task is served with the selected filter and either home pickup. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_direct_and_delayed_parallel_capture_give_the_same_room_and_all_paid_futures
import Theorems.Thm_APFSeeker_at_the_actual_launch_both_fifth_entries_are_blank_and_the_field_selects_one_offer

set_option autoImplicit false

namespace Seeker.Prepare275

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

theorem named (C : NNReal) (hc : 1 ≤ C) (m : Memory) (q : Bool) :
    let hr := respects C hc
    let x := next m q
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    InClass C gTwo x sameWord.val ∧ history C hr x Coupling.trial (finishAt m q) keys 3 ∧
    step gTwo gTwo (TurnWriter.writer site) (six x) (written x) ∧
    history C hr (src m) (trial m q) (finishAt m q) (bill q) (amount q) := by
  intro hr x
  obtain ⟨j,k,l,_⟩ := Witness271.fourService C hc hr m true
  obtain ⟨a,t,c,_⟩ := serve C hc hr m q
  exact ⟨j,k,l,a,t,c,historyAt C hc m q⟩

end Seeker.Prepare275
