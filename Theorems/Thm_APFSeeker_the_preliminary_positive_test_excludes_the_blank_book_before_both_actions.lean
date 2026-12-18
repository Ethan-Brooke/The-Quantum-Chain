/-
APF Foundation Ledger — private research, Seeker 275
name: APFSeeker_the_preliminary_positive_test_excludes_the_blank_book_before_both_actions
title: Reading before the response requires the earlier parallel entry even at larger capacity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272, Choice273 and Request274.
statement: Reading before the response requires the earlier parallel entry even at larger capacity. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_at_the_actual_launch_both_fifth_entries_are_blank_and_the_field_selects_one_offer
import Theorems.Thm_APFSeeker_both_lower_and_parallel_contacts_remain_possible_after_the_cheap_capture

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

theorem responseAt (C : NNReal) (hc : 1 ≤ C) (m : Memory) (q i : Bool) :
    Executes step (response i) (joined (finishAt m q)) (final m q i) ∧
    satisfies C (respects C hc) (final m q i) :=
  actHere C _ _ (reference m) (serve C hc (respects C hc) m q).2.2.2.2
    (lights C hc m q i).1 (historyAt C hc m q).2.1 i

theorem ask (C : NNReal) (hc : 1 ≤ C) (m : Memory) (q g i : Bool) (z : Room) :
    Executes step (full m q g i) (src m) z ↔
      (g = false ∨ (q = true ∧ i = true)) ∧
      Executes step (response i) (joined (finishAt m q)) z := by
  rw [full,Start256.splitAfter (historyAt C hc m q).1,request,executes_append]
  cases g
  · simp only [Bool.false_eq_true,if_false,true_or,true_and]
    constructor
    · rintro ⟨v,h,t⟩
      have eq : v = joined (finishAt m q) :=
        (Pair083.reached83 _ h).symm.trans (Pair083.reached83 _ (freeHops _).2.2.2.2.1)
      subst v
      exact t
    · exact fun h => ⟨_,(freeHops _).2.2.2.2.1,h⟩
  · simp only [if_true,Request274.reading,(lights C hc m q i).2,Bool.true_eq_false,false_or]
    constructor
    · rintro ⟨_,⟨h,rfl⟩,t⟩
      exact ⟨h,t⟩
    · exact fun ⟨h,t⟩ => ⟨_,⟨h,rfl⟩,t⟩

theorem cost (C : NNReal) (hc : 1 ≤ C) (m : Memory) (q g i : Bool) :
    charge (full m q g i) = insert (Sum.inl (bit i)) (bill q) := by
  rw [full,charge_append,keysTrial C hc (respects C hc),freeRequest]
  have h : (Sum.inl slot : Rec gTwo) ∈ bill q := by
    cases q <;> simp [bill,paid,four]
  ext k
  simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton]
  grind

theorem guarded (C : NNReal) (hc : 1 ≤ C) (m : Memory) (q i : Bool) :
    InClass C gTwo (src m) ⟨gTwo,full m q true i⟩ ↔
    q = true ∧ i = true ∧ 5 ≤ cap C gTwo := by
  constructor
  · intro h
    obtain ⟨z,en⟩ := h.1
    have e := ((ask C hc m q true i z).mp en).1.resolve_left (by decide)
    obtain ⟨rfl,rfl⟩ := e
    have fit : calibration gTwo (charge (full m true true true)) ≤ cap C gTwo := h.2
    rw [cost C hc,bill,if_pos rfl,paid,Finset.insert_idem] at fit
    exact ⟨rfl,rfl,le_trans (Request274.count true).ge fit⟩
  · rintro ⟨rfl,rfl,room⟩
    refine ⟨⟨_,(ask C hc m true true true _).mpr
      ⟨Or.inr ⟨rfl,rfl⟩,(responseAt C hc m true true).1⟩⟩,?_⟩
    change calibration gTwo (charge (full m true true true)) ≤ _
    rw [cost C hc,bill,if_pos rfl,paid,Finset.insert_idem]
    exact le_trans (Request274.count true).le room

end Seeker.Prepare275
