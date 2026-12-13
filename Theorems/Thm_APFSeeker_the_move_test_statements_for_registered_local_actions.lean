/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_the_move_test_statements_for_registered_local_actions
title: Move test in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, MoveTest146.lean and its original source and build records.
statement: Establishes move test results for registered local actions, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_intertwine_statements_for_registered_local_actions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room)

open Seeker.TwoHomes145 (remote)

open Seeker.Split146 (endpoint leftPacket rightPacket whereAt spent)

open Seeker.HomeMove146 (out)

open Seeker.FieldLap130 (singleLap)

open APFPaper6.TwoWaysGrid (pairF)

namespace Seeker.MoveTest146

private theorem emptyLeft : singleLap leftPacket site = ⟨0,0,0,0⟩ := by decide +kernel

private theorem emptyRight : singleLap rightPacket remote = ⟨0,0,0,0⟩ := by decide +kernel

theorem present (m : Seeker.Contact.Memory) (moved test : Bool) :
    runs (Split146.make test) (out moved (endpoint m)) ↔ moved ≠ test := by
  obtain ⟨left,right⟩ := HomeMove146.onProduct _ _ _ (Split146.product m)
  change TwoWaysGrid.openAt test (whereAt test) true (out moved (endpoint m)).1.2 ↔ _
  cases moved <;> cases test
  · rw [right]
    apply iff_of_false _ (by simp)
    rintro ⟨p,h⟩
    change TwoWays.secondOpen true (TwoWays.pairOf (leftPacket p) (singleLap rightPacket remote)) at h
    rw [emptyRight] at h
    simp [TwoWays.secondOpen,MarkWorld.SideOpen,TwoWays.pairOf,TwoWays.cmul] at h
  · rw [right]
    apply iff_of_true _ (by decide)
    exact ⟨⟨1,1,3⟩,by unfold TwoWays.firstOpen; decide +kernel⟩
  · rw [left]
    apply iff_of_true _ (by decide)
    exact ⟨⟨1,1,1⟩,by unfold TwoWays.secondOpen MarkWorld.SideOpen; decide +kernel⟩
  · rw [left]
    apply iff_of_false _ (by simp)
    rintro ⟨q,h⟩
    change TwoWays.firstOpen true (TwoWays.pairOf (singleLap leftPacket site) (rightPacket q)) at h
    rw [emptyLeft] at h
    simp [TwoWays.firstOpen,TwoWays.pairOf,TwoWays.cmul] at h

theorem offered (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b first moved test : Bool)
    (m : Seeker.Contact.Memory) :
    let x := FirstPairRecord.start site b m
    let route := Intertwine146.history first [moved]
    let s := out moved (endpoint m)
    let z := Split146.gain test s
    let w := route.append (Split146.get test)
    (InClass C gTwo x ⟨gTwo,w⟩ ↔ moved ≠ test ∧ 6 ≤ cap C gTwo) ∧
    s.1.1 (Split146.key test) = true ∧
    (moved ≠ test → Executes step w x z ∧
      (∀ p, p = site ∨ p = remote → ∀ t ∈ (alignTwo C hr p).carried, t.val (Return.cls C z) = true) ∧
      charge w = spent ∧ (∀ ε, Price086.bill86 ε w = 6*ε) ∧
      (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,w.append u⟩ ↔
        (∃ t, Executes step u z t) ∧ calibration gTwo (spent ∪ charge u) ≤ cap C gTwo)) := by
  intro x route s z w
  obtain ⟨_,_,_,_,_,_,reached,hTask,_,paid,_,_,future⟩ := Intertwine146.named C hc hr b first m [moved]
  have small : charge (Split146.get test) ⊆ spent := by
    rw [Split146.chargeGet]
    cases test <;> simp [spent]
  have whole : charge w = spent := by
    change charge ((Intertwine146.history first [moved]).append (Split146.get test)) = _
    rw [charge_append,paid,Finset.union_eq_left.mpr small]
  have can : (∃ u, Executes step (Split146.get test) s u) ↔ moved ≠ test := by
    constructor
    · rintro ⟨u,_,⟨h,_⟩,_⟩
      exact (present m moved test).mp h
    · intro ne
      exact ⟨_,Split146.runGet s test ((present m moved test).mpr ne)⟩
  constructor
  · rw [future,Finset.union_eq_left.mpr small,Split146.size]
    exact and_congr_left fun _ => can
  constructor
  · change (out moved (endpoint m)).1.1 _ = _
    rw [Address146.books]
    cases test
    · exact (Split146.packetBits m).2
    · exact (Split146.packetBits m).1
  intro ne
  have ran : Executes step w x z := (executes_append step _ _ _ _).2
    ⟨_,reached,Split146.runGet s test ((present m moved test).mpr ne)⟩
  refine ⟨ran,?_,whole,?_,?_⟩
  · intro p hp t ht
    have h := hTask p hp t ht
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
    change d.val z = true
    change d.val s = true at h
    rcases Finset.mem_insert.mp hd with eq | member
    · subst d
      change Function.update s.1.1 (Split146.key test) true (pairKey p) = true
      rw [Function.update_of_ne (by intro e; cases e)]
      exact h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp member
      exact h
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [whole,Split146.size,mul_comm]
  · intro j u
    simpa only [whole] using Close124.fitsAfter C w ran u

end Seeker.MoveTest146
