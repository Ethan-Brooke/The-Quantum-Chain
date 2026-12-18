/-
APF Foundation Ledger — private research, Seeker 264
name: APFSeeker_the_same_record_can_survive_either_knock_order_but_the_fixed_cut_matters
title: The mark and row can be tested together but the same retained row can follow opposite knock orders
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Gate258, Write259 and Probe262.
statement: The mark and row can be tested together but the same retained row can follow opposite knock orders. Supplied original world and source. The two clock positions are offered.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_adjacent_positive_comparison_runs_through_service_at_four_addresses

set_option autoImplicit false

namespace Seeker.Order264

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord)
open Seeker.Past245 (W)
open Seeker.Knock132 (nativeWord after)
open Seeker.Contact249 (choose upper)
open Seeker.Past245 (twiceHere)
open Seeker.Timing247 (onset captured)
open Seeker.Arrival255 (src delay later)
open Seeker.Start256 (pause atTime savedBit watch remaining splitAfter)
open Seeker.Gate258 (lead arrive agrees)
open Seeker.Write259 (cleared focused)
open Seeker.Probe262 (gate ask spent)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.FieldLap130 (lap)
open Seeker.Match128 (six)

theorem early (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    let x := Probe262.start m i
    Executes step (listen i (savedBit m) i) (src m) (heard m i) ∧
    Executes step (nativeWord 0) (heard m i) (after 0 (heard m i)) ∧
    (written x).1.1 (Probe262.address i) = true ∧
    Return.cls C (written x) ≠ (alignTwo C hr site).carrier ∧
    Executes step (ask i) (ready x) (ready x) ∧
    history C hr (src m) (checked i (savedBit m) i) (ready x) (spent i) 4 := by
  intro x
  obtain ⟨_,_,_,_,_,_,_,_,lit,no,_,read,h⟩ :=
    carry C hc hr m i _ (launch m i) (filterCost m i)
  exact ⟨(together m i _ i _).mpr ⟨rfl,rfl,rfl⟩,Knock132.nativeRuns 0 _,lit,no,read,h⟩

theorem admitted (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i b j : Bool) :
    InClass C gTwo (src m) ⟨gTwo,checked i b j⟩ ↔
      savedBit m = b ∧ i = j ∧ 4 ≤ cap C gTwo := by
  have h : InClass C gTwo (src m) ⟨gTwo,checked i (savedBit m) i⟩ ↔ 4 ≤ cap C gTwo :=
    (early C hc hr m i).2.2.2.2.2.2.2.2.2.1
  constructor
  · intro a
    obtain ⟨z,r⟩ := a.1
    simp only [checked,filtered,executes_append] at r
    obtain ⟨_,⟨_,⟨_,⟨_,⟨q,t,_⟩,_⟩,_⟩,_⟩,_⟩ := r
    obtain ⟨x,y,_⟩ := (together m i b j q).mp t
    subst b j
    exact ⟨rfl,rfl,h.mp a⟩
  · rintro ⟨rfl,rfl,k⟩
    exact h.mpr k

theorem bothMenus (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    ((∃ b, InClass C gTwo (src m) ⟨gTwo,checked i b b⟩) ↔
      agrees (arrive m i) ∧ 4 ≤ cap C gTwo) ∧
    ((∃ b, InClass C gTwo (src m) ⟨gTwo,checked i b (!b)⟩) ↔
      ¬ agrees (arrive m i) ∧ 4 ≤ cap C gTwo) := by
  simp only [admitted C hc hr,Gate258.matchIff]
  cases savedBit m <;> cases i <;> simp

theorem late (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    let x := Probe262.start m false
    Executes step (cross m i) (src m) (meet m) ∧
    Executes step (lateStart m i) (src m) x ∧
    (written x).1.1 (Probe262.address false) = true ∧
    Executes step (ask false) (ready x) (ready x) ∧
    history C hr (src m) (lateRead m i) (ready x) (spent false) 4 ∧
    (agrees (arrive m i) ↔ savedBit m = i) := by
  intro x
  obtain ⟨_,_,_,_,_,_,_,_,lit,_,_,read,h⟩ :=
    carry C hc hr m false _ (afterEither m i) (laterCost m i)
  exact ⟨(merge m i).1,afterEither m i,lit,read,h,Gate258.matchIff m i⟩

theorem justAfter (m : Memory) (i j : Bool) :
    runs (gate j) (after 0 (arrive m i)) ↔ j = i :=
  (gateOn (x := after 0 (arrive m i)) (y := arrive m i) rfl j).trans
    ((gateOn (cut m i) j).trans (Probe262.sideIff m i j))

end Seeker.Order264
