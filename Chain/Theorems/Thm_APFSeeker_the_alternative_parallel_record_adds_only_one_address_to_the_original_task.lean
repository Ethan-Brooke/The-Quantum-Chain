/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_the_alternative_parallel_record_adds_only_one_address_to_the_original_task
title: The parallel pair test adds a single new key and preserves the carried task
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: The parallel pair test adds a single new key and preserves the carried task. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheParallelHomeTestInPlaceOfTheSecondContact

set_option autoImplicit false

namespace Seeker.Choice273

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
open Seeker.Witness271 (four five slot atGate matched)
open Seeker.Fork240 (hops joined both endRoom finish close takeSide after first singleTest
  test readBoth entry check pos keeps readIff firstRun keptTask notPair freeHops)
open Seeker.Witness271 (back inlet serves bothOrders)
open Seeker.Home263 (outputField)
open Seeker.Raw267 (reference)
open Seeker.Contact272 (completed reached front atFirst atSecond checkTwo contacts firstDone)

open Seeker.FieldLap130 (cost)

theorem freeReturn (x : Room) :
    Executes step returnFlight x (backHome x) ∧ charge returnFlight = ∅ := by
  refine ⟨(executes_append step _ _ _ _).mpr ⟨_,FieldLap130.run true x,
    FieldLap130.run false _⟩,?_⟩
  rw [returnFlight,charge_append,cost,cost,Finset.union_empty]

theorem fifth : calibration gTwo testBill = 5 := by
  have f : (Sum.inl parallelKey : Rec gTwo) ∉ four := by
    rw [four,show keys = resource gTwo (pKeepTwo site).val from rfl,
      ServingMotion.original_records]
    decide
  have h := Witness271.amounts.1
  change (four.card : NNReal) = 4 at h
  change ((insert (Sum.inl parallelKey : Rec gTwo) four).card : NNReal) = 5
  rw [Finset.card_insert_of_notMem f]
  push_cast
  rw [h]
  norm_num

theorem parallelBill (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (e a : Bool) : charge (route m e a) = testBill := by
  have t : charge parallelTest = {Sum.inl parallelKey} := by
    simp [parallelTest,parallelRead,parallelMake,Word.single,charge,keptByFragments,
      keptFrag,TiedGrid.kf,inlE,parallelKey]
  rw [route,charge_append,(either C hc hr m e a).2.2.2.2.1,
    charge_append,(freeReturn Fork240.here).2,Finset.empty_union,t]
  ext k
  simp only [testBill,Finset.mem_insert,Finset.mem_union,Finset.mem_singleton]
  exact or_comm

theorem newEntry (x : Room) (h : runs parallelMake x) :
    Executes step parallelTest x (act parallelMake x) ∧
    (act parallelMake x).1.1 parallelKey = true := by
  have k : (act parallelMake x).1.1 parallelKey = true := by
    change Function.update x.1.1 parallelKey true parallelKey = true
    exact Function.update_self ..
  exact ⟨⟨_,⟨h,rfl⟩,_,⟨k,rfl⟩,rfl⟩,k⟩

theorem keptAfter (C : NNReal) (hr : Respects C) (x : Room)
    (t : satisfies C hr x) : satisfies C hr (act parallelMake (backHome x)) := by
  apply keptTask C hr _ _ t
  · change Function.update x.1.1 parallelKey true (TiedGrid.pairRec (0,0) site false) = _
    exact Function.update_of_ne (by decide) _ _
  · rfl

end Seeker.Choice273
