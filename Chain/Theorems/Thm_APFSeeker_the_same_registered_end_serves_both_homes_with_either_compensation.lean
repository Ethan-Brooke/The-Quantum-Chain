/-
APF Foundation Ledger — private research, Seeker 223
name: APFSeeker_the_same_registered_end_serves_both_homes_with_either_compensation
title: Both homes remain served and a single charged test sees the chosen sign
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, 146 registration, 222 sign test, TwoG and JointSheets.
statement: Both homes remain served and a single charged test sees the chosen sign. The compensation is a chosen word.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_home_guard_and_both_compensations_reuse_the_registered_keys
import Theorems.Thm_APFSeeker_the_restored_ring_selects_the_sign_seen_by_the_wire

set_option autoImplicit false

namespace Seeker.Homes223

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFMark.Inside (twoModulators sideAt)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (pairF JField)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (whereAt endpoint spent)
open Seeker.Knock132 (afterMem nativeWord after)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFSib.JointSheets

open Seeker.Price086 (bill86)

theorem preserve (C : NNReal) (hr : Respects C) (s z : Room)
    (met : full C hr s) (book : z.1.1 = s.1.1)
    (own : ∀ i : Fin 2, value (z.2.1 i) = true) : full C hr z := by
  intro p hp t ht
  have ok := met p hp t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val s = true at ok
  change d.val z = true
  rcases Finset.mem_insert.mp hd with h | h
  · subst d
    change z.1.1 (TiedGrid.pairRec (0,0) p false) = true
    rw [book]
    exact ok
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    change sideAt twoModulators.dims twoModulators.content i z.2 = true
    simp only [sideAt,own i,Bool.true_or]

theorem routeRun (C : NNReal) (hr : Respects C) (first a tag : Bool) (x s : Room)
    (before : Executes step (Intertwine146.history first []) x s)
    (met : full C hr s) (paid : charge (Intertwine146.history first []) = spent)
    (bit : s.1.1 (Split146.key a) = true) :
    let z := turned tag (ready s)
    Executes step (route first a tag) x z ∧ full C hr z ∧
    charge (route first a tag) = spent ∧
    (∀ ε, bill86 ε (route first a tag) = 6 * ε) ∧
    (InClass C gTwo x ⟨gTwo,route first a tag⟩ ↔ 6 ≤ cap C gTwo) ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,(route first a tag).append u⟩ ↔
      (∃ y, Executes step u z y) ∧ calibration gTwo (spent ∪ charge u) ≤ cap C gTwo := by
  intro z
  obtain ⟨loaded,sub⟩ := Held094.setMemory94 base base s
  have ran : Executes step (route first a tag) x z := by
    apply (executes_append step _ _ _ _).mpr
    exact ⟨ready s,(executes_append step _ _ _ _).mpr ⟨s,before,loaded⟩,kickRuns a tag _ bit⟩
  have cost : charge (route first a tag) = spent := by
    rw [route,charge_append,charge_append,paid,setup,Finset.union_eq_left.mpr
      (Finset.Subset.trans sub oldKeys),Finset.union_eq_left.mpr (covered a tag)]
  refine ⟨ran,preserve C hr s z met rfl ?_,cost,?_,?_,?_⟩
  · intro i
    change value ((retag tag (ready s).2).1 i) = true
    rw [retained]
    rfl
  · intro ε
    change ε * calibration gTwo (charge (route first a tag)) = 6 * ε
    rw [cost,Split146.size,mul_comm]
  · change ((∃ y, Executes step (route first a tag) x y) ∧
      calibration gTwo (charge (route first a tag)) ≤ cap C gTwo) ↔ _
    rw [cost,Split146.size]
    exact and_iff_right ⟨z,ran⟩
  · intro t u
    rw [Close124.fitsAfter C _ ran,cost]

theorem detector (C : NNReal) (hr : Respects C) (first a tag : Bool) (x s : Room)
    (ran : Executes step (route first a tag) x (turned tag (ready s)))
    (met : full C hr (turned tag (ready s))) (paid : charge (route first a tag) = spent) :
    let z := turned tag (ready s)
    charge (tested first a tag) = spent ∧ (∀ ε, bill86 ε (tested first a tag) = 6 * ε) ∧
    (InClass C gTwo x ⟨gTwo,tested first a tag⟩ ↔ tag = true ∧ 6 ≤ cap C gTwo) ∧
    (InClass C gTwo x ⟨gTwo,tested first a tag⟩ →
      Executes step (tested first a tag) x (Sheet222.seen z) ∧ full C hr (Sheet222.seen z) ∧
      ∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,(tested first a tag).append u⟩ ↔
        (∃ y, Executes step u (Sheet222.seen z) y) ∧
        calibration gTwo (spent ∪ charge u) ≤ cap C gTwo) := by
  intro z
  have sub := Finset.Subset.trans Sheet222.scanCost oldKeys
  have cost : charge (tested first a tag) = spent := by
    rw [tested,charge_append,paid,Finset.union_eq_left.mpr sub]
  have bound : InClass C gTwo x ⟨gTwo,tested first a tag⟩ ↔
      0 < scoreJM (Sheet222.joint z.2) Sheet222.ref ∧ 6 ≤ cap C gTwo := by
    rw [tested,Close124.fitsAfter C _ ran,Sheet222.scanIff,paid,
      Finset.union_eq_left.mpr sub,Split146.size]
  refine ⟨cost,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge (tested first a tag)) = 6 * ε
    rw [cost,Split146.size,mul_comm]
  · rw [bound,markScore tag s]
    cases tag <;> norm_num
  · intro ad
    have yes (i : Fin 2) : value ((Sheet222.seen z).2.1 i) = true :=
      (Sheet222.answer z.2 i).mpr (bound.mp ad).1
    have e : Executes step (tested first a tag) x (Sheet222.seen z) := by
      apply (executes_append step _ _ _ _).mpr
      exact ⟨z,ran,Sheet222.seen z,⟨trivial,rfl⟩,Sheet222.seen z,⟨yes 0,rfl⟩,rfl⟩
    refine ⟨e,preserve C hr z _ met rfl yes,?_⟩
    intro t u
    rw [Close124.fitsAfter C _ e,cost]

end Seeker.Homes223
