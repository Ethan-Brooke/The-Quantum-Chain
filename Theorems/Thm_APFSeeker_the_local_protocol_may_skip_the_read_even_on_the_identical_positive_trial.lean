/-
APF Foundation Ledger — private research, Seeker 276
name: APFSeeker_the_local_protocol_may_skip_the_read_even_on_the_identical_positive_trial
title: The exact domain and price of the two protocols on the same reached preparation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Choice273, Request274 and Prepare275.
statement: The exact domain and price of the two protocols on the same reached preparation. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_local_make_and_test_keep_the_whole_price_from_the_original_source
import Theorems.Thm_APFSeeker_every_early_read_before_a_remake_has_a_full_job_replacement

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

theorem required (r : Bool) : requiresOld (contact r) ↔ r = true := by
  cases r
  · change (reads parallelMake ∨ (¬ Prepare275.uses parallelMake ∧ _)) ↔ _
    exact iff_of_false (fun h => h.elim False.elim
      (fun y => y.1 ((contacts parallelMake).mpr (Or.inr rfl)))) (by decide)
  · exact iff_of_true (Or.inl rfl) rfl

theorem canRun (C : NNReal) (hc : 1 ≤ C) (m : Memory) (q r : Bool) :
    can (contact r) (incoming m q) ↔ r = false ∨ q = true := by
  obtain ⟨a,b,_,_⟩ := arrived C hc m q
  constructor
  · rintro ⟨z,e⟩
    cases r
    · exact Or.inl rfl
    · obtain ⟨_,⟨ok,_⟩,_⟩ := e
      exact Or.inr (b.symm.trans ok)
  · intro h
    exact ⟨_,(Start256.splitAfter a _ _).mp (((actual C hc m q r).1).mpr h)⟩

theorem paidIff (C : NNReal) (hc : 1 ≤ C) (m : Memory) (q r : Bool) :
    InClass C gTwo (src m) ⟨gTwo,receipt m q r⟩ ↔
      (r = false ∨ q = true) ∧ 5 ≤ cap C gTwo := by
  constructor
  · intro h
    obtain ⟨z,e⟩ := h.1
    have a := (arrived C hc m q).1
    have ok := (canRun C hc m q r).mp ⟨z,(Start256.splitAfter a _ _).mp e⟩
    exact ⟨ok,(job C hc m q r ok).2.2.2.2.1.mp h⟩
  · exact fun h => (job C hc m q r h.1).2.2.2.2.1.mpr h.2

theorem laterAdmission (C : NNReal) (hc : 1 ≤ C) (m : Memory) {g : Ctx}
    (v : Word Fr gTwo g) (q r : Bool) (ok : r = false ∨ q = true) :
    InClass C gTwo (src m) ⟨g,(receipt m q r).append v⟩ ↔
      InClass C gTwo (src m) ⟨g,(receipt m true true).append v⟩ := by
  rw [(job C hc m q r ok).2.2.2.2.2 v,
    (job C hc m true true (Or.inr rfl)).2.2.2.2.2 v]

end Seeker.Before276
