/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_one_ingredient_where_a_reading_is_turned_over_by_a_step_done_twice_some_reading_is_turned_over_by_the_step_so_the_reverse_holds_the_crossing_and_the_ring_together
title: One ingredient, not two: the reverse holds the crossing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-03 17:34 Pacific: "i feel liek there is a simplication
 hanging in the air here..." A remark and no ruling. This seat's file of 17:33 on when the ring is in the
 state, imported.
status: PROVED as stated. Built at this seat with no message. For any type of states and any step. No world
 of the inputs is named. Nothing is derived from the inputs.
statement: in words. 1. Where some reading is turned over by a step done twice, some reading is turned over
 by the step itself: the first reading set against itself one step on. 2. So that one thing gives both: a
 side the step crosses, and a pair of readings that steps by the quarter turn along it. The page of 17:33
 named two ingredients, the crossing and the reverse. The second holds the first. The other way fails, by
 that page's theorem 3: the mark's two values have the crossing and no reverse.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_pair_of_readings_steps_by_the_quarter_turn_along_a_step_exactly_when_some_reading_is_turned_over_by_the_step_done_twice_so_the_marks_own_two_values_hold_no_ring

set_option autoImplicit false

namespace APFSib.OneIngredient

/-- 1. A reading turned over by the step done twice gives a reading turned over by the step. -/
theorem where_a_reading_is_turned_over_by_a_step_done_twice_some_reading_is_turned_over_by_the_step
    {X : Type*} (re : X → X) (s : X → Bool) (hs : ∀ y, s (re (re y)) = !s y) :
    ∃ d : X → Bool, ∀ y, d (re y) = !d y := by
  refine ⟨fun y => xor (s y) (s (re y)), fun y => ?_⟩
  show xor (s (re y)) (s (re (re y))) = !xor (s y) (s (re y))
  rw [hs y]
  cases s y <;> cases s (re y) <;> rfl

/-- 2. So the one thing gives both: a side the step crosses, and a pair that steps by the quarter turn. -/
theorem where_a_reading_is_turned_over_by_a_step_done_twice_the_step_crosses_a_side_and_a_pair_of_readings_steps_by_the_quarter_turn_along_it
    {X : Type*} (re : X → X) (s : X → Bool) (hs : ∀ y, s (re (re y)) = !s y) :
    (∃ d : X → Bool, ∀ y, d (re y) = !d y) ∧
      ∃ a b : X → Bool, ∀ y, a (re y) = !b y ∧ b (re y) = a y :=
  ⟨where_a_reading_is_turned_over_by_a_step_done_twice_some_reading_is_turned_over_by_the_step re s hs,
    (APFSib.RingInTheState.a_pair_of_readings_steps_by_the_quarter_turn_along_a_step_exactly_when_some_reading_is_turned_over_by_the_step_done_twice
      re).2 ⟨s, hs⟩⟩

end APFSib.OneIngredient
