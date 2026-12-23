/-
name: APFSib_if_what_two_hold_is_two_added_parts_throughout_one_that_steps_and_one_that_stays_the_part_that_stays_is_nought
title: If what two hold is two added parts throughout, one that steps and one that stays, the part that stays is nought
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, 21 December 2026, 20:37 Pacific; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Let what they hold be the sum of two rules that add in the one's number, one that takes its step and one that stays. The one
    that stays is nought, and the whole takes the step.
 2. If the split may be made afresh at each state, the opposite rule passes.
note: So "its own" has to mean the same part from step to step. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_if_what_two_hold_takes_one_step_or_none_in_each_ones_own_step_and_adds_in_each_number_then_a_turn_of_either_is_a_turn_of_it_the_same_way_round
import Definitions.Def_APFSib_WhatTwoHoldTakesOneStepOrNoneInEachOnesOwnStep

set_option autoImplicit false

namespace APFSib.PartlyItsOwn

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing APFSib.OneStepOrNone

/-- **If the parts are parts throughout, the part that is not its own is nought.** What they hold, as it depends on the first's
number, is `own + rest`, each adding in that number. In the first's step `own` takes the step and `rest` stays. -/
theorem the_part_that_stays_is_nought (own rest : G →+ G) (ho : ∀ x, own (quarter * x) = quarter * own x)
    (hr : ∀ x, rest (quarter * x) = rest x) (x : G) : rest x = 0 ∧ (own + rest) (quarter * x) = quarter * (own + rest) x := by
  have z : ∀ x, rest x = 0 := by
    intro x
    have t : rest (-x) = rest x := by rw [← twice, hr, hr]
    rw [map_neg] at t
    exact only_nought _ (Or.inl t.symm)
  refine ⟨z x, ?_⟩
  simp only [AddMonoidHom.add_apply, ho, z, add_zero]

/-- **Control.** If the split may be made afresh at each state, and need not add, the opposite rule passes. So the parts must be
parts throughout. -/
theorem a_split_made_afresh_lets_the_opposite_rule_through :
    ∀ x : G, ∃ own rest : G, own + rest = star x ∧ quarter * own + rest = star (quarter * x) := by
  intro x
  refine ⟨quarter * star x, (1 - quarter) * star x, by ring, ?_⟩
  have sk : star quarter = -quarter := by decide
  rw [star_mul, sk]
  linear_combination (star x) * q2

end APFSib.PartlyItsOwn
