/-
APF Foundation Ledger — private research, Seeker 274
name: APFSeeker_all_tasks_of_the_unchanged_serving_word_survive_both_preparations
title: The original writer runs on each whole field and its keeper meets the full task
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272 and Choice273.
statement: The original writer runs on each whole field and its keeper meets the full task. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_preparations_leave_the_identical_whole_gate_field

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

open Seeker.Match128 (six)

theorem serve (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (b : Bool) :
    let x := gate m b
    InClass C gTwo x sameWord.val ∧ history C hr x Coupling.trial (served m b) keys 3 ∧
    step gTwo gTwo (TurnWriter.writer site) (six x) (written x) ∧
    (written x).1.2 = returned (reference m) ∧ (served m b).1.2 = returned (reference m) := by
  intro x
  let j := common (packet (reference m))
  obtain ⟨go,h⟩ := Home263.serviceAtSlice x j false (merge m b).2.2.2
    (numeric (reference m) b).2.2.2.2.2
  obtain ⟨a,t,c⟩ := Source241.fullRun C hc hr x go
  have eq := h.trans (Source241.fieldAtWrite _ j rfl)
  exact ⟨a,t,c,eq,eq⟩

theorem equalInputs (m : Memory) :
    (gate m false).1.2 = (gate m true).1.2 ∧ (gate m false).2 = (gate m true).2 ∧
    (served m false).2 = (served m true).2 := by
  have a := merge m false
  have b := merge m true
  refine ⟨a.2.1.trans b.2.1.symm,a.2.2.1.trans b.2.2.1.symm,?_⟩
  unfold served
  rw [Order264.postMarks,Order264.postMarks]
  exact congrArg _ (a.2.2.1.trans b.2.2.1.symm)

end Seeker.Request274
