/-
APF Foundation Ledger — private research, Seeker 276
name: APFSeeker_the_serving_word_cannot_serve_the_extra_parallel_distinction
title: The original three keys exclude the parallel task and the local protocols keep exactly four
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Choice273, Request274 and Prepare275.
statement: The original three keys exclude the parallel task and the local protocols keep exactly four. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_parallel_read_separates_profiles_but_the_remake_can_join_them
import Theorems.Thm_APFSeeker_the_two_contacts_are_protocols_with_the_same_actual_record_use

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

theorem outside (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    let hr := respects C hc
    let d := (APFB06.taskEquiv (InClass C gTwo) (Delta gTwo) (hr gTwo)).symm parallelSide
    let S := (alignTwo C hr site).carried
    d ∉ S ∧ sameWord ∈ Retarget.joints C hr gTwo S ∧
      (∀ T, sameWord ∈ Retarget.joints C hr gTwo T → d ∉ T) ∧
      address ∉ resource gTwo sameWord.val := by
  intro hr d S
  have base := Derivation.exactTask C hr
  have missing : d ∉ S := by
    intro e
    have ok := (historyAt C hc m false).2.1 d e
    exact Bool.false_ne_true ((gap C hc m).2.2.2.1.symm.trans ok)
  refine ⟨missing,base.1,?_,?_⟩
  · intro T e mbr
    exact missing ((base.2.2.2 T).mp e mbr)
  · rw [base.2.1,show keys = resource gTwo (pKeepTwo site).val from rfl,
      ServingMotion.original_records]
    decide

theorem fourKeys (r : Bool) : calibration gTwo (charge (contact r)) = 4 := by
  have miss : address ∉ keys := by
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    decide
  have h := Fork240.basic
  change (keys.card : NNReal) = 3 at h
  rw [spent]
  change ((insert address keys).card : NNReal) = 4
  rw [Finset.card_insert_of_notMem miss]
  push_cast
  rw [h]
  norm_num

end Seeker.Before276
