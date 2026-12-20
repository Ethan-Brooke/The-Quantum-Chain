/-
APF Foundation Ledger — private research, Seeker 230
name: APFSeeker_the_exchanged_held_relay_retains_addition_turn_and_weight_but_reverses_the_second_answer
title: Even the same weight law and first calibration allow the reverse second answer on held lists
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 562 and 564, APFOccupant.AnyRings, APFSib.Links and Seeker 228.
statement: Even the same weight law and first calibration allow the reverse second answer on held lists. The links and product preparations are supplied.
note: No lane. No claim that the ring families are installed, that the stored marks supply them or that a counted premise is discharged.
-/
import Theorems.Thm_APFSeeker_two_single_member_responses_fix_every_additive_turn_equivariant_held_relay

set_option autoImplicit false

namespace Seeker.Held230

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFSib.Links APFOne.Quarter

open APFOccupant.HeldRing

theorem mirror :
    ∃ G : Cell → Cell, let R := fun x => view (G x)
      (∀ a b c d : Beads, R (a ++ c,b ++ d) = nadd (R (a,b)) (R (c,d))) ∧
      (∀ x, R (spin x) = iTurn (R x)) ∧
      (∀ x, weight (R x) = 2 * weight (view x)) ∧
      (∀ a, R (a,[]) = MarkWorld.relay (view (a,[]))) ∧
      ∃ z : {s : APFPaper5.K1.SideAndRing.St // held s}, z.val = H3 ∧
        R ([],[z]) = ⟨1,-1,-1,1⟩ ∧
        MarkWorld.relay (view ([],[z])) = ⟨-1,1,1,-1⟩ := by
  let G := fun x : Cell => ((mix x).2,(mix x).1)
  let swap := fun q : Num4 => (⟨q.y,q.z,q.r,q.x⟩ : Num4)
  have eq (x : Cell) : view (G x) = swap (MarkWorld.relay (view x)) := by
    rw [← mixView]
    rfl
  refine ⟨G,?_⟩
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a b c d
    rw [eq,eq,eq]
    simp only [swap,view,appendNumber,Zsqrtd.re_add,Zsqrtd.im_add,MarkWorld.relay,nadd,Num4.mk.injEq]
    omega
  · intro x
    rw [eq,eq,spinView,APFOne.AWaysCarrying.relay_iTurn]
    simp [swap,iTurn,turnInPlace,qmul]
  · intro x
    rw [eq]
    simp only [swap, weight, MarkWorld.relay]
    ring
  · intro a
    rw [eq]
    have e : number [] = 0 := by decide
    simp [swap,MarkWorld.relay,view,e]
  · have hz : held H3 := (held_iff _).mpr (.inr (.inr (.inl rfl)))
    let z : {s : APFPaper5.K1.SideAndRing.St // held s} := ⟨H3,hz⟩
    refine ⟨z,rfl,?_⟩
    have h : number [z] = ⟨1,1⟩ := by
      rw [number, show family [z] = [fun _ => H3] from rfl]
      decide
    have e : number [] = 0 := by decide
    rw [eq,view,h,e]
    unfold swap
    decide

end Seeker.Held230
