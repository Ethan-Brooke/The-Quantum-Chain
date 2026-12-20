/-
APF Foundation Ledger — private research, Seeker 274
name: APFSeeker_the_same_offer_runs_at_five_or_six_according_to_the_actual_earlier_key
title: With the guard omitted both routes execute and only the crossed route adds a sixth key
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272 and Choice273.
statement: With the guard omitted both routes execute and only the crossed route adds a sixth key. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_full_task_still_holds_after_the_chosen_lower_or_parallel_response
import Theorems.Thm_APFSeeker_the_other_request_uses_one_more_key_and_each_request_has_a_native_read

set_option autoImplicit false

namespace Seeker.Request274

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

theorem completed (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (b i : Bool) :
    let x := served m b
    Executes step (response i) (joined x) (target x i) ∧
    history C hr (src m) (whole m b false i) (target x i) (unionKeys b i) (size b i) := by
  intro x
  have before := prefixRun C hc hr m b
  obtain ⟨doIt,task⟩ := actHere C hr x (reference m) (serve C hc hr m b).2.2.2.2
    (recorded C hc hr m b i).1 before.2.1 i
  have en : Executes step (whole m b false i) (src m) (target x i) := by
    refine (executes_append step _ _ _ _).mpr ⟨_,before.1,?_⟩
    exact (executes_append step hops (response i) _ _).mpr
      ⟨_,(freeHops x).2.2.2.2.1,doIt⟩
  have pay := allKeys C hc hr m b false i
  exact ⟨doIt,en,task,pay,Relative225.price C _ _ _ en _ pay _ (price b i)⟩

theorem bareIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (b i : Bool) :
    InClass C gTwo (src m) ⟨gTwo,whole m b false i⟩ ↔
      (if i = b then (5 : NNReal) else 6) ≤ cap C gTwo :=
  (completed C hc hr m b i).2.2.2.2.2.1

end Seeker.Request274
