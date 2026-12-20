/-
APF Foundation Ledger — private research, Seeker 275
name: APFSeeker_the_original_service_at_the_new_cut_keeps_the_entire_carried_task
title: The actual writer and keeper still carry every member of the original task
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272, Choice273 and Request274.
statement: The actual writer and keeper still carry every member of the original task. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_destinations_of_the_first_filter_arrive_at_the_same_service_field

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

theorem serve (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (q : Bool) :
    let x := next m q
    InClass C gTwo x sameWord.val ∧ history C hr x Coupling.trial (finishAt m q) keys 3 ∧
    step gTwo gTwo (TurnWriter.writer site) (six x) (written x) ∧
    (written x).1.2 = field (reference m) ∧ (finishAt m q).1.2 = field (reference m) := by
  intro x
  let j := value (reference m)
  obtain ⟨en,h⟩ := Home263.serviceAtSlice x j false (merge m q).2.2.2
    (number (reference m) q).2.2.2.2
  obtain ⟨a,t,c⟩ := Source241.fullRun C hc hr x en
  have eq := h.trans (Source241.fieldAtWrite _ j rfl)
  exact ⟨a,t,c,eq,eq⟩

theorem equalMarks (m : Memory) : (finishAt m false).2 = (finishAt m true).2 := by
  unfold finishAt
  rw [Order264.postMarks,Order264.postMarks]
  exact congrArg _ ((merge m false).2.2.1.trans (merge m true).2.2.1.symm)

end Seeker.Prepare275
