/-
APF Foundation Ledger — private research, Seeker 274
name: APFSeeker_the_other_request_uses_one_more_key_and_each_request_has_a_native_read
title: Each whole request pays the union of the two indicated addresses and the common four
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272 and Choice273.
statement: Each whole request pays the union of the two indicated addresses and the common four. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_whole_service_histories_cost_five_and_keep_their_exact_earlier_keys
import Definitions.Def_APFSeeker_TheMatchedAndCrossedRequestsOnTheReturnedReceiver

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

theorem responseKeys (i : Bool) :
    charge (response i) = {Sum.inl (bit i),Sum.inl slot} := by
  cases i
  · change charge ((checkTwo false).append close) = _
    rw [charge_append,(finish Fork240.here).2,Finset.union_empty,Contact272.sameCharge]
    rfl
  · have t : charge parallelTest = {Sum.inl parallelKey} := by
      simp [parallelTest,parallelRead,parallelMake,Word.single,charge,keptByFragments,
        keptFrag,TiedGrid.kf,inlE,parallelKey]
    change charge (((front true).append close).append (returnFlight.append parallelTest)) = _
    rw [charge_append,charge_append,(finish Fork240.here).2,Finset.union_empty,
      Choice273.frontBill,charge_append,(Choice273.freeReturn Fork240.here).2,
      Finset.empty_union,t,Finset.union_comm,Finset.singleton_union]
    rfl

theorem approachKeys (i : Bool) : charge (approach i) = {Sum.inl (bit i)} := by
  have h := (freeHops Fork240.here).2.2.2.2.2
  cases i
  · change charge (hops.append (.single (check false false))) = _
    rw [charge_append,h,Finset.empty_union]
    simp [check,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE,bit,entry]
  · change charge ((Word.single parallelRead).append hops) = _
    rw [charge_append,h,Finset.union_empty]
    simp [parallelRead,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE,bit,parallelKey]

theorem allKeys (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (b g i : Bool) :
    charge (whole m b g i) = unionKeys b i := by
  rw [whole,charge_append,exactPay C hc hr,request,charge_append,responseKeys]
  cases g <;> simp only [Bool.false_eq_true,if_false,if_true,approachKeys,
    (freeHops Fork240.here).2.2.2.2.2] <;> ext k <;>
    simp only [unionKeys,paid,four,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,
      Finset.mem_singleton] <;> tauto

theorem price (b i : Bool) : calibration gTwo (unionKeys b i) = size b i := by
  by_cases h : i = b
  · subst i
    simpa only [unionKeys,paid,Finset.insert_idem,size,if_true] using count b
  have f : (Sum.inl (bit i) : Rec gTwo) ∉ paid b := by
    rw [paid,four,show keys = resource gTwo (pKeepTwo site).val from rfl,
      ServingMotion.original_records]
    cases b <;> cases i <;> first | contradiction | decide
  have n := count b
  change ((paid b).card : NNReal) = 5 at n
  change ((insert (Sum.inl (bit i) : Rec gTwo) (paid b)).card : NNReal) = size b i
  rw [Finset.card_insert_of_notMem f,size,if_neg h]
  push_cast
  rw [n]
  norm_num

end Seeker.Request274
