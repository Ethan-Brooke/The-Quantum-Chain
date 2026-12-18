/-
APF Foundation Ledger — private research, Seeker 276
name: APFSeeker_every_early_read_before_a_remake_has_a_full_job_replacement
title: Every served job with a parallel remake can forgo the earlier reads at the same whole price
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Choice273, Request274 and Prepare275.
statement: Every served job with a parallel remake can forgo the earlier reads at the same whole price. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_early_read_deletion_preserves_all_later_endpoints_and_whole_kept_sets
import Theorems.Thm_APFSeeker_only_the_domain_requirement_forces_an_early_read_on_the_two_receivers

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

theorem sameJob (C : NNReal) (hc : 1 ≤ C) (m : Memory) (w : W)
    (p : remakes w) (z : Room) (S : Finset (Rec gTwo)) (n : NNReal)
    (job : history C (respects C hc) (src m) (runFrom m true w) z S n) :
    ∃ v : W, Skip w v ∧ ¬requiresOld v ∧ remakes v ∧
      ∀ q, history C (respects C hc) (src m) (runFrom m q v) z S n := by
  obtain ⟨v,t⟩ := build w
  obtain ⟨nold,pv⟩ := clean t
  have mk := pv.mpr p
  obtain ⟨cost,run⟩ := presentLaw C hc m t p
  have ea := (run z).mp job.1
  obtain ⟨eb,eq⟩ := transfer C hc m v mk nold z ea
  have a := cost.symm.trans job.2.2.1
  have b := eq.symm.trans a
  have price : calibration gTwo S = n := by
    have pay := job.2.2.2.1 1
    rw [Price086.bill86,one_mul,mul_one] at pay
    rw [← job.2.2.1]
    exact pay
  refine ⟨v,t,nold,mk,?_⟩
  intro q
  cases q
  · exact ⟨eb,job.2.1,b,Relative225.price C _ _ _ eb S b n price⟩
  · exact ⟨ea,job.2.1,a,Relative225.price C _ _ _ ea S a n price⟩

end Seeker.Before276
