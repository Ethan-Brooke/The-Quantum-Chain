/-
APF Foundation Ledger — private research, Seeker 276
name: APFSeeker_early_read_deletion_preserves_all_later_endpoints_and_whole_kept_sets
title: A prior read before a remake can be skipped with every later endpoint and complete bill fixed
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Choice273, Request274 and Prepare275.
statement: A prior read before a remake can be skipped with every later endpoint and complete bill fixed. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_typed_word_has_a_version_skipping_just_the_early_reads
import Theorems.Thm_APFSeeker_the_early_reads_test_the_old_entry_and_do_nothing_else
import Theorems.Thm_APFSeeker_the_same_record_is_paid_after_skipping_reads_before_a_remake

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

theorem presentLaw (C : NNReal) (hc : 1 ≤ C) (m : Memory) {g : Ctx}
    {w v : Word Fr gTwo g} (t : Skip w v) (p : remakes w) :
    charge (runFrom m true w) = charge (runFrom m true v) ∧
    ∀ z, Executes step (runFrom m true w) (src m) z ↔
      Executes step (runFrom m true v) (src m) z := by
  unfold runFrom
  rw [charge_append,charge_append,sameCost t p]
  refine ⟨rfl,fun z => ?_⟩
  have e := (historyAt C hc m true).1
  rw [Start256.splitAfter e,Start256.splitAfter e,factor t]
  exact and_iff_left (fun _ => (gap C hc m).2.2.1)

theorem allLater (C : NNReal) (hc : 1 ≤ C) (m : Memory) {g : Ctx}
    {w v : Word Fr gTwo g} (t : Skip w v) (p : remakes w)
    {k : Ctx} (u : Word Fr g k) :
    let a := (runFrom m true w).append u
    let b := (runFrom m true v).append u
    charge a = charge b ∧
    (∀ z, Executes step a (src m) z ↔ Executes step b (src m) z) ∧
    (InClass C gTwo (src m) ⟨k,a⟩ ↔ InClass C gTwo (src m) ⟨k,b⟩) ∧
    (∀ R : St k → Finset (Rec gTwo) → Prop,
      (∃ z, Executes step a (src m) z ∧ R z (charge a)) ↔
      (∃ z, Executes step b (src m) z ∧ R z (charge b))) := by
  intro a b
  obtain ⟨cost,run⟩ := presentLaw C hc m t p
  have eq : charge a = charge b := by
    unfold a b
    rw [charge_append,charge_append,cost]
  have ends (z : St k) : Executes step a (src m) z ↔ Executes step b (src m) z := by
    unfold a b
    rw [executes_append,executes_append]
    exact exists_congr fun y => and_congr_left' (run y)
  refine ⟨eq,ends,?_,?_⟩
  · change ((∃ z, Executes step a (src m) z) ∧ calibration gTwo (charge a) ≤ cap C gTwo) ↔
      ((∃ z, Executes step b (src m) z) ∧ calibration gTwo (charge b) ≤ cap C gTwo)
    rw [eq]
    exact and_congr_left' (exists_congr ends)
  · intro R
    rw [eq]
    exact exists_congr fun z => and_congr_left' (ends z)

end Seeker.Before276
