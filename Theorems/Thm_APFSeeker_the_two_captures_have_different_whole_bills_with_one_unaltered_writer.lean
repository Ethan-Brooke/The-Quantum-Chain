/-
APF Foundation Ledger — private research, Seeker 275
name: APFSeeker_the_two_captures_have_different_whole_bills_with_one_unaltered_writer
title: The alternative captures reuse the old opposed address or add the parallel address
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272, Choice273 and Request274.
statement: The alternative captures reuse the old opposed address or add the parallel address. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoEarlierOffersAtTheReachedFirstFilter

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

theorem price (q : Bool) : calibration gTwo (bill q) = amount q := by
  cases q
  · exact Witness271.amounts.1
  · exact Request274.count true

theorem keysTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (q : Bool) :
    charge (trial m q) = bill q := by
  have u := (Witness271.routePrice C hc hr m true).1
  rw [Witness271.service,charge_append,Coupling.cost.2.1] at u
  have p : (Sum.inl Write259.key : Rec gTwo) ∈ four := by
    rw [four,show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    decide
  have single : charge (Word.single (pickup q)) =
      {Sum.inl (TiedGrid.pairRec (0,0) site q)} := by
    simp [pickup,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE]
  rw [trial,prepare,firstPick,charge_append,charge_append,charge_append,charge_append,
    Request274.one,single,Coupling.cost.2.1,Finset.union_right_comm,
    Finset.union_right_comm (charge (Witness271.launch m true)) _ keys,u]
  have present : (Sum.inl slot : Rec gTwo) ∈ four := Finset.mem_insert_self ..
  cases q
  · change four ∪ ({Sum.inl slot} ∪ {Sum.inl Write259.key}) ∪ {Sum.inl slot} = four
    ext k
    simp only [Finset.mem_union,Finset.mem_singleton]
    grind
  · change four ∪ ({Sum.inl slot} ∪ {Sum.inl (bit true)}) ∪ {Sum.inl slot} = paid true
    ext k
    simp only [Finset.mem_union,Finset.mem_singleton,Request274.paid,Finset.mem_insert]
    grind

theorem freeRequest (i : Bool) (g : Bool) : charge (request g i) =
    {Sum.inl (bit i),Sum.inl slot} := by
  rw [request,charge_append,Request274.responseKeys]
  cases g <;> simp only [Bool.false_eq_true,if_false,if_true,Request274.approachKeys,
    (freeHops Fork240.here).2.2.2.2.2] <;> ext k <;>
    simp only [Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,
      Finset.mem_singleton] <;> tauto

end Seeker.Prepare275
