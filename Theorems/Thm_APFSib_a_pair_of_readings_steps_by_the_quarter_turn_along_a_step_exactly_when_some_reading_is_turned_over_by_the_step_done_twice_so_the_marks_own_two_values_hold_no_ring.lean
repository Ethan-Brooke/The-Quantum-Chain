/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_a_pair_of_readings_steps_by_the_quarter_turn_along_a_step_exactly_when_some_reading_is_turned_over_by_the_step_done_twice_so_the_marks_own_two_values_hold_no_ring
title: When the ring is in the state: exactly when over and back turns something over
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-03 17:26 Pacific: "good, do all those things", to this
 seat's line "state the B9 target for re-entrant forms in Lean and try to prove it or break it". A direction
 and no ruling. The target as put in this seat's audit of 17:23: where a context holds a distinction, it holds
 each re-entrant form driven by it. The archive's modulator_division (statement read today). Near it: the
 builder's pass 189, which has the forward half in a supplied world of a side and the ring.
status: PROVED as stated. Built at this seat with no message. For any type of states and any step. No world
 of the inputs is named. The target of 17:23 is BROKEN as it was put: theorem 3.
statement: in words. A pair of readings steps by the quarter turn along a step when, at each state, the
 first after the step is the second turned over, and the second after the step is the first. That is how
 the archive's modulator steps its two outputs. 1. Such a pair exists exactly when some reading is turned
 over by the step done twice. 2. Where the step done twice brings even one state back to itself, there is
 no such pair. 3. So the mark's own context, two values and the crossing, holds no such pair: it holds its
 wave and cannot hold a ring. 4. A side that the step crosses is never the reading that the step done
 twice turns over: the ring needs something the side does not read. 5. A control: one side and one sign the
 side does not read, the sign turned over by over and back. It holds such a pair.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Logic.Basic

set_option autoImplicit false

namespace APFSib.RingInTheState

/-- 1. A pair of readings that steps by the quarter turn along a step exists exactly when some reading is
turned over by the step done twice. -/
theorem a_pair_of_readings_steps_by_the_quarter_turn_along_a_step_exactly_when_some_reading_is_turned_over_by_the_step_done_twice
    {X : Type*} (re : X → X) :
    (∃ a b : X → Bool, ∀ y, a (re y) = !b y ∧ b (re y) = a y) ↔
      ∃ s : X → Bool, ∀ y, s (re (re y)) = !s y := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨a, fun y => by rw [(h (re y)).1, (h y).2]⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, fun y => !s (re y), fun y => ⟨(Bool.not_not _).symm, by
      show (!s (re (re y))) = s y
      rw [hs y]; exact Bool.not_not _⟩⟩

/-- 2. Where the step done twice brings some state back to itself, there is no such pair. -/
theorem where_a_step_done_twice_brings_some_state_back_to_itself_no_pair_of_readings_steps_by_the_quarter_turn_along_it
    {X : Type*} (re : X → X) (y : X) (hy : re (re y) = y) :
    ¬ ∃ a b : X → Bool, ∀ z, a (re z) = !b z ∧ b (re z) = a z := by
  rintro ⟨a, b, h⟩
  have h1 : a (re (re y)) = !a y := by rw [(h (re y)).1, (h y).2]
  rw [hy] at h1
  cases hv : a y <;> rw [hv] at h1 <;> exact absurd h1 (by decide)

/-- 3. The mark's own context, two values and the crossing, holds no such pair. -/
theorem in_the_marks_own_context_of_two_values_no_pair_of_readings_steps_by_the_quarter_turn_along_the_crossing :
    ¬ ∃ a b : Bool → Bool, ∀ z : Bool, a (!z) = !b z ∧ b (!z) = a z :=
  where_a_step_done_twice_brings_some_state_back_to_itself_no_pair_of_readings_steps_by_the_quarter_turn_along_it
    (fun z : Bool => !z) false rfl

/-- 4. A side that the step crosses is not turned over by the step done twice. -/
theorem a_side_that_a_step_crosses_is_as_it_was_after_the_step_done_twice
    {X : Type*} (re : X → X) (d : X → Bool) (hc : ∀ y, d (re y) = !d y) (y : X) :
    d (re (re y)) = d y := by
  rw [hc (re y), hc y]; exact Bool.not_not _

/-- 5. A control: one side and one sign the side does not read. The step crosses the side, over and back
turns the sign over, and the state holds a pair that steps by the quarter turn. -/
theorem a_side_with_one_sign_it_does_not_read_turned_over_by_over_and_back_holds_a_pair_that_steps_by_the_quarter_turn :
    (∀ z : Bool × Bool, ((fun w : Bool × Bool => (!w.1, xor w.2 w.1)) z).1 = !z.1) ∧
      (∀ z : Bool × Bool,
        ((fun w : Bool × Bool => (!w.1, xor w.2 w.1)) ((fun w : Bool × Bool => (!w.1, xor w.2 w.1)) z)).2 =
          !z.2) ∧
      ∃ a b : Bool × Bool → Bool, ∀ z,
        a ((fun w : Bool × Bool => (!w.1, xor w.2 w.1)) z) = !b z ∧
          b ((fun w : Bool × Bool => (!w.1, xor w.2 w.1)) z) = a z := by
  have h2 : ∀ z : Bool × Bool,
      ((fun w : Bool × Bool => (!w.1, xor w.2 w.1)) ((fun w : Bool × Bool => (!w.1, xor w.2 w.1)) z)).2 =
        !z.2 := by
    rintro ⟨d, g⟩
    cases d <;> cases g <;> rfl
  exact ⟨fun _ => rfl, h2,
    (a_pair_of_readings_steps_by_the_quarter_turn_along_a_step_exactly_when_some_reading_is_turned_over_by_the_step_done_twice
      (fun w : Bool × Bool => (!w.1, xor w.2 w.1))).2 ⟨fun z => z.2, h2⟩⟩

end APFSib.RingInTheState
