/-
APF Foundation Ledger — private research, Seeker 274
name: APFSeeker_the_books_first_differ_by_one_earlier_contact_on_each_side
title: The two early contacts leave precisely the indicated service unions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272 and Choice273.
statement: The two early contacts leave precisely the indicated service unions. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoPriorRecordsFromOnePhysicalStart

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

theorem one : charge carry = {Sum.inl slot} := by
  change keptFrag gTwo _ _ Pre128.t0 ∪ (keptFrag gTwo _ _ lower ∪
    (keptFrag gTwo _ _ Pre128.t1 ∪ (keptFrag gTwo _ _ Pre128.t2 ∪ charge (lap true)))) = _
  rw [FieldLap130.cost]
  simp [Pre128.t0,Pre128.t1,Pre128.t2,lower,keptFrag,TiedGrid.kf,inlE,slot]

theorem two : charge secondCarry = {Sum.inl (entry false false)} := by
  change keptFrag gTwo _ _ (tick .first) ∪ (keptFrag gTwo _ _ secondLow ∪
    (keptFrag gTwo _ _ (tick .second) ∪
    (keptFrag gTwo _ _ (tick .third) ∪ charge (lap false)))) = _
  rw [FieldLap130.cost]
  simp [tick,secondLow,keptFrag,TiedGrid.kf,inlE,entry,TiedGrid.wayRec]
  rfl

theorem exactPay (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (b : Bool) :
    charge (service m b) = paid b := by
  have old := Home263.old C hc hr m true true
  have p : (Sum.inl Write259.key : Rec gTwo) ∈ keys := by
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    decide
  have single (i : Bool) : charge (Word.single (pickup i)) =
      {Sum.inl (TiedGrid.pairRec (0,0) site i)} := by
    simp [pickup,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE]
  rw [service,sourceWord,charge_append,charge_append,charge_append,one,
    Coupling.cost.2.1,seedWord,charge_append,single]
  have u : charge (toStart m true true) ∪ keys = keys := Finset.union_eq_right.mpr old
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,one,two]
  · change charge (toStart m true true) ∪
        ({Sum.inl (bit false)} ∪ {Sum.inl Write259.key}) ∪ {Sum.inl slot} ∪ keys = _
    rw [Finset.union_right_comm,Finset.union_right_comm (charge (toStart m true true)) _ keys,u]
    ext k
    simp only [Finset.mem_union,Finset.mem_singleton,paid,four,Finset.mem_insert]
    grind
  · change charge (toStart m true true) ∪
        ({Sum.inl slot} ∪ {Sum.inl (bit true)}) ∪ {Sum.inl slot} ∪ keys = _
    rw [Finset.union_right_comm,Finset.union_right_comm (charge (toStart m true true)) _ keys,u]
    ext k
    simp only [Finset.mem_union,Finset.mem_singleton,paid,four,Finset.mem_insert]
    tauto

end Seeker.Request274
