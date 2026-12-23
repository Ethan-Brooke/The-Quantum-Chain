/-
name: APFSib_if_what_two_hold_takes_one_step_or_none_in_each_ones_own_step_and_adds_in_each_number_then_a_turn_of_either_is_a_turn_of_it_the_same_way_round
title: If what two hold takes one step or none in each one's own step, and adds in each number, then a turn of either is a turn of it, the same way round
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, 21 December 2026, 20:36 Pacific (MSG Sib 654); research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. One step of a held drawing is a quarter turn forward; to come back by one is three steps.
 2. If each step moves a value by one step or none, and two steps reverse it, then each step moves it by one.
 3. So for a rule that adds in each number and takes one step or none in each one's own step, which may differ from state to state:
    a turn of either is a turn of what they hold, the same way round; it is a fixed number times the product; and with the two
    changed over the numbers are the same.
 4. The product meets both conditions. The opposite rule goes back by one, which is three steps, and does not.
note: The author's meaning of "own step" to Sib, 20:35: everything that is its own takes that one step, and everything else stays. Whether that is a structural reading of the installed sentence or added content is the Auditor's to say. Given the adding, the condition and P10's second sentence say the same. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_WhatTwoHoldTakesOneStepOrNoneInEachOnesOwnStep
import Theorems.Thm_APFSib_one_step_of_the_first_takes_its_own_two_marks_and_what_the_second_has_left_on_its_strip_by_the_same_round_while_the_second_stays
import Definitions.Def_APFSib_TheTwoSidesOfADrawingOnAStrip

set_option autoImplicit false

namespace APFSib.OneStepOrNone

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing APFSib.OwnStep

/-- One step of any held drawing is a quarter turn forward, and never back. To come back by one is three steps. -/
theorem a_step_is_forward {y : FamilyN 1} (h : settled y) :
    reading (advance y) 0 = quarter * reading y 0 ∧
      reading (advance (advance (advance y))) 0 = -(quarter * reading y 0) := by
  have e1 : reading (advance y) 0 = quarter * reading y 0 := step y h 0
  have e2 : reading (advance (advance y)) 0 = quarter * reading (advance y) 0 := step _ (fixed h) 0
  have e3 : reading (advance (advance (advance y))) 0 = quarter * reading (advance (advance y)) 0 := step _ (fixed (fixed h)) 0
  have q : quarter * quarter = -1 := by decide
  exact ⟨e1, by rw [e3, e2, e1]; linear_combination (quarter * reading y 0) * q⟩

theorem q2 : quarter * quarter = -1 := by decide

theorem twice (x : G) : quarter * (quarter * x) = -x := by rw [← mul_assoc, q2, neg_one_mul]

/-- Nothing but nought is its own reverse, or a quarter turn from it. -/
theorem only_nought (z : G) (h : z = -z ∨ quarter * z = -z) : z = 0 := by
  have a : z.re = 0 ∧ z.im = 0 := by
    rcases h with h | h
    · have r := congrArg Zsqrtd.re h; have i := congrArg Zsqrtd.im h
      simp at r i; omega
    · have r := congrArg Zsqrtd.re h; have i := congrArg Zsqrtd.im h
      simp [quarter] at r i; omega
  exact Zsqrtd.ext a.1 a.2

/-- The kernel. If each step moves a value by one step or none, and two steps reverse it, then each step moves it by one. -/
theorem so_it_takes_the_step (f : G → G) (hs : ∀ x, f (quarter * x) = f x ∨ f (quarter * x) = quarter * f x)
    (hr : ∀ x, f (-x) = -f x) (x : G) : f (quarter * x) = quarter * f x := by
  rcases hs x with h | h
  · have t := hs (quarter * x)
    rw [twice, hr, h] at t
    have z : f x = 0 := only_nought _ (t.imp Eq.symm (fun e => e.symm))
    rw [h, z, mul_zero]
  · exact h

section

variable (B : G →+ G →+ G) (h1 : one_step_or_none_first B) (h2 : one_step_or_none_second B)

include h1 h2

/-- **P10's second sentence.** A turn of either of the two is a turn of what they hold together, the same way round. -/
theorem a_turn_of_either (x y : G) : B (quarter * x) y = quarter * B x y ∧ B x (quarter * y) = quarter * B x y :=
  ⟨so_it_takes_the_step (fun x => B x y) (fun x => h1 x y) (fun x => by simp) x,
    so_it_takes_the_step (fun y => B x y) (fun y => h2 x y) (fun y => by simp) y⟩

/-- **So what two hold is the product, up to one fixed number.** -/
theorem it_is_the_product (x y : G) : B x y = B 1 1 * (x * y) := by
  have ex : ∀ z : G, z = z.re • (1 : G) + z.im • (quarter * 1) := by
    intro z; apply Zsqrtd.ext <;> simp [quarter]
  have t := fun x y => a_turn_of_either B h1 h2 x y
  conv_lhs => rw [ex x, ex y]
  simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.coe_smul, Pi.smul_apply, (t _ _).1, (t _ _).2]
  conv_rhs => rw [ex x, ex y]
  simp only [zsmul_eq_mul]
  ring

/-- Changed over, the numbers are the same (record 244's, one ring each). -/
theorem changed_over (x y : G) : B x y = B y x := by
  rw [it_is_the_product B h1 h2, it_is_the_product B h1 h2 y x, mul_comm x y]

end

theorem the_product_meets_it : one_step_or_none_first product ∧ one_step_or_none_second product :=
  ⟨fun x y => Or.inr (mul_assoc quarter x y), fun x y => Or.inr (mul_left_comm x quarter y)⟩

/-- **The opposite rule does not.** In the first's one step what they hold would go back by one, which is three steps. -/
theorem the_opposite_rule_goes_back : ∀ x y : G, star (quarter * x) * y = quarter ^ 3 * (star x * y) ∧
    ¬ (∀ x y : G, star (quarter * x) * y = star x * y ∨ star (quarter * x) * y = quarter * (star x * y)) := by
  have sk : star quarter = -quarter := by decide
  have q3 : quarter ^ 3 = -quarter := by decide
  intro x y
  refine ⟨by rw [star_mul, sk, q3]; ring, fun h => ?_⟩
  have := h 1 1
  revert this; decide

end APFSib.OneStepOrNone
