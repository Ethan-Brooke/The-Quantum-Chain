/-
APF Foundation Ledger — private research, Seeker 265
name: APFSeeker_any_finite_number_of_original_services_keeps_the_full_task_and_the_three_keys
title: The original whole service repeats any finite number of times with the full task and unchanged paid futures
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Fork240, Source242, Home263 and Order264.
statement: The original whole service repeats any finite number of times with the full task and unchanged paid futures. Supplied original world and source. The source and the two approach lengths are given.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_actual_serving_finish_can_serve_again_under_the_original_word

set_option autoImplicit false

namespace Seeker.Next265

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)

theorem repeated (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (firstRun : Executes step Coupling.trial x y) (n : ℕ) :
    ∃ z, Executes step (copies n) y z ∧ (∃ t, Executes step Coupling.trial t z) ∧
      InClass C gTwo z = InClass C gTwo y := by
  induction n with
  | zero => exact ⟨y,rfl,⟨x,firstRun⟩,rfl⟩
  | succ n ih =>
    obtain ⟨u,go,⟨t,last⟩,same⟩ := ih
    obtain ⟨_,h,_,e⟩ := reuse C hc hr last
    exact ⟨ready u,(executes_append step _ _ _ _).mpr ⟨u,go,h.1⟩,⟨u,h.1⟩,e.trans same⟩

theorem stable (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x y a : Room} (run : Executes step Coupling.trial x y)
    (p : Word Fr gTwo gTwo) (base : history C hr a p y keys 3) (n : ℕ) :
    let q := p.append (copies n)
    ∃ z, Executes step (copies n) y z ∧ history C hr a q z keys 3 ∧
      InClass C gTwo a ⟨gTwo,q⟩ ∧ InClass C gTwo z = InClass C gTwo y ∧
      ∀ {g : Ctx} (v : Word Fr gTwo g),
        InClass C gTwo a ⟨g,q.append v⟩ ↔ InClass C gTwo a ⟨g,p.append v⟩ := by
  intro q
  obtain ⟨z,go,⟨t,last⟩,e⟩ := repeated C hc hr run n
  have ok : Executes step q a z := (executes_append step _ _ _ _).mpr ⟨_,base.1,go⟩
  have k := bill n p base.2.2.1
  have b := Relative225.price C _ _ _ ok _ k 3 Fork240.basic
  have h : satisfies C hr z := Home100.taskOnFlight C hr last 0
  refine ⟨z,go,⟨ok,h,k,b⟩,b.2.1.mpr (Fork240.capacity C hc),e,?_⟩
  intro g v
  rw [b.2.2 v,base.2.2.2.2.2 v]
  have sub : charge v ⊆ keys ∪ charge v := Finset.subset_union_right
  have fit (budget : calibration gTwo (keys ∪ charge v) ≤ cap C gTwo) :
      calibration gTwo (charge v) ≤ cap C gTwo := by
    apply le_trans _ budget
    unfold calibration
    exact_mod_cast Finset.card_le_card sub
  constructor
  · rintro ⟨u,l⟩
    have available : InClass C gTwo z ⟨g,v⟩ := ⟨u,fit l⟩
    rw [e] at available
    exact ⟨available.1,l⟩
  · rintro ⟨u,l⟩
    have available : InClass C gTwo y ⟨g,v⟩ := ⟨u,fit l⟩
    rw [← e] at available
    exact ⟨available.1,l⟩

end Seeker.Next265
