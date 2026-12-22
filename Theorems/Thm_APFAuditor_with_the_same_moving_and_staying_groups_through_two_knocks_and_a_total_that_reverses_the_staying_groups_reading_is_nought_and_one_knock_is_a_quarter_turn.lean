/-
name: APFAuditor_with_the_same_moving_and_staying_groups_through_two_knocks_and_a_total_that_reverses_the_staying_groups_reading_is_nought_and_one_knock_is_a_quarter_turn
title: With the same moving and staying groups through two knocks, and a total that reverses, the staying group's reading is nought, and one knock is a quarter turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (267), Closet branch auditor/267-09ddd3ec, 21 December 2026; research, carried
 under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Choose the moving and the staying entries at the first cut, and keep them through two knocks. If the total is then reversed, the
    staying entries read nought together, though there may be some, and after one knock the total was a quarter turn on.
 2. The same on the actual lists of held rings. A new choice may be made for each starting state and each of the two.
 3. For a rule that reverses with each input, that two-step condition and the turn say the same.
 4. Regrouped afresh at each cut, the backward answer passes one knock; kept through two, no backward answer but nought does.
 5. That what two hold is spanned by the values does not give the reversal: a rule that does not add in the first input is shown.
note: The Auditor's answer to MSG Sib 654. P10's second sentence stays in place: that the joint's reading is of the same original contributions through the three cuts is not shown. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_TheSameTwoGroupsThroughTwoKnocks
import Theorems.Thm_APFSib_if_what_two_hold_takes_one_step_or_none_in_each_ones_own_step_and_adds_in_each_number_then_a_turn_of_either_is_a_turn_of_it_the_same_way_round
import Definitions.Def_APFSib_WhatTwoHoldTakesOneStepOrNoneInEachOnesOwnStep

set_option autoImplicit false

namespace Auditor267

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing

open APFSib.OneStepOrNone

theorem fixed_zero {z z' z'' m r : G} (a : z = m + r) (b : z' = quarter * m + r)
    (c : z'' = quarter * (quarter * m) + r) (rev : z'' = -z) :
    r = 0 ∧ z' = quarter * z := by
  rw [twice] at c
  have e : r = -r := by linear_combination -a - c + rev
  have zr := only_nought r (.inl e)
  exact ⟨zr, by rw [a, b, zr, add_zero, add_zero]⟩

/-- At the source this requires only two steps on the same moving list and
    the same remainder. The list of stationary entries need not be empty. -/
theorem held_lists (u v : FamilyN 1) (hu : settled u)
    (rev : reading (advance (advance u) ++ v) 0 = -reading (u ++ v) 0) :
    reading v 0 = 0 ∧ reading (advance u ++ v) 0 = quarter * reading (u ++ v) 0 := by
  have d : reading (advance u) 0 = quarter * reading u 0 := step u hu 0
  have e : reading (advance (advance u)) 0 = quarter * reading (advance u) 0 := step _ (fixed hu) 0
  exact fixed_zero (add u v) (by rw [add, d]) (by rw [add, e, d]) rev

/-- Exact logical cost on an odd scalar map. -/
theorem split_iff (f : G → G) (rev : ∀ x, f (-x) = -f x) :
    (∀ x, splitAt (f x) (f (quarter*x)) (f (quarter*(quarter*x)))) ↔
    (∀ x, f (quarter*x) = quarter*f x) := by
  constructor
  · intro p x
    obtain ⟨_, _, a, b, c⟩ := p x
    exact (fixed_zero a b c (by rw [twice, rev])).2
  · intro h x
    exact ⟨f x, 0, by simp, by rw [h, add_zero], by rw [h, h, add_zero]⟩

/-- Each grouping may depend on the position and on the stepping member. -/
theorem either_member (B : G →+ G →+ G)
    (left : ∀ x y, splitAt (B x y) (B (quarter*x) y) (B (quarter*(quarter*x)) y))
    (right : ∀ x y, splitAt (B x y) (B x (quarter*y)) (B x (quarter*(quarter*y)))) (x y : G) :
    B (quarter*x) y = quarter*B x y ∧ B x (quarter*y) = quarter*B x y :=
  ⟨(split_iff (fun u => B u y) (by simp)).mp (fun u => left u y) x,
   (split_iff (fun v => B x v) (by simp)).mp (right x) y⟩

/-- Rechoosing a partition at each reading without transporting its members
    admits the reverse law. This is a numerical decomposition only. -/
theorem regroup (z : G) :
    ∃ m r : G, z = m + r ∧ -(quarter * z) = quarter * m + r := by
  refine ⟨quarter*z, z - quarter*z, by ring, ?_⟩
  rw [twice]
  ring

theorem backwards_fails (z : G) (hn : z ≠ 0) : ¬splitAt z (-(quarter*z)) (-z) := by
  rintro ⟨m,r,a,b,c⟩
  have h := (fixed_zero a b c rfl).2
  have hq : quarter*z = 0 := only_nought _ (.inl h.symm)
  exact hn ((mul_eq_zero.mp hq).resolve_left (by decide))

theorem span_control :
    (∀ z, gate 1 z = z) ∧ (∀ x y, gate (quarter*x) y = gate x y) ∧
    (∀ x y, gate x (quarter*y) = quarter*gate x y) ∧
    gate (quarter*1) 1 ≠ quarter*gate 1 1 := by
  have hq : quarter ≠ 0 := by decide
  refine ⟨by simp [gate], by simp [gate, mul_eq_zero, hq], ?_, by decide⟩
  intro x y
  unfold gate
  split <;> simp

end Auditor267
