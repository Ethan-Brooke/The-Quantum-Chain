/-
APF Foundation Ledger — private research, Seeker 276
name: APFSeeker_local_make_and_test_keep_the_whole_price_from_the_original_source
title: Both local processes can have the original source and the identical five keys when they run
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Choice273, Request274 and Prepare275.
statement: Both local processes can have the original source and the identical five keys when they run. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_contacts_are_protocols_with_the_same_actual_record_use
import Theorems.Thm_APFSeeker_the_original_receiver_reaches_the_parallel_make_with_either_old_bit
import Theorems.Thm_APFSeeker_the_original_keeper_repeats_after_the_local_parallel_contact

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

theorem arriveKeys (C : NNReal) (hc : 1 ≤ C) (m : Memory) (q : Bool) :
    charge (arrival m q) = bill q := by
  have h : Sum.inl slot ∈ bill q := by
    cases q <;> simp [bill,paid,four]
  rw [arrival,runFrom,charge_append,(historyAt C hc m q).2.2.1,pathPrice,
    Finset.union_singleton,Finset.insert_eq_of_mem h]

theorem total (C : NNReal) (hc : 1 ≤ C) (m : Memory) (q r : Bool) :
    charge (receipt m q r) = paid true := by
  rw [receipt,charge_append,arriveKeys C hc,spent,localSet]
  have k : keys ⊆ bill q := by
    have z : keys ⊆ four := Finset.subset_insert ..
    cases q
    · exact z
    · exact Finset.Subset.trans z (Finset.subset_insert ..)
  rw [Finset.union_insert,Finset.union_eq_left.mpr k]
  cases q
  · rfl
  · simp [bill,address,paid,bit]

theorem actual (C : NNReal) (hc : 1 ≤ C) (m : Memory) (q r : Bool) :
    (Executes step (receipt m q r) (src m) (result m) ↔ r = false ∨ q = true) ∧
    satisfies C (respects C hc) (result m) := by
  obtain ⟨a,b,o,y⟩ := arrived C hc m q
  have ok := (early C hc m).2.1
  rw [← y] at ok
  have t := localRun C hc _ r o ok
  rw [y,b] at t
  rw [receipt,Start256.splitAfter a]
  exact t

theorem job (C : NNReal) (hc : 1 ≤ C) (m : Memory) (q r : Bool)
    (guard : r = false ∨ q = true) :
    history C (respects C hc) (src m) (receipt m q r) (result m) (paid true) 5 := by
  obtain ⟨e,s⟩ := actual C hc m q r
  have cost := total C hc m q r
  exact ⟨e.mpr guard,s,cost,Relative225.price C _ _ _ (e.mpr guard) _ cost 5
    (Request274.count true)⟩

end Seeker.Before276
