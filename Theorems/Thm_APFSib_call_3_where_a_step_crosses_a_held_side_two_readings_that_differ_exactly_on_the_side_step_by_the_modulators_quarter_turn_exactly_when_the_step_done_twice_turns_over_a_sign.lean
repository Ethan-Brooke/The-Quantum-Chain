/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_call_3_where_a_step_crosses_a_held_side_two_readings_that_differ_exactly_on_the_side_step_by_the_modulators_quarter_turn_exactly_when_the_step_done_twice_turns_over_a_sign
title: Call 3. Where a step crosses a held side, two readings that differ exactly on the side and that step by
 the modulator's quarter turn at each crossing are there exactly when the step done twice turns over a sign
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to the builder, 2026-12-03 18:14 Pacific, as the builder's record 104 gives it: "Sign turned -
 agree. Let's use the polarization work to go farther here and derive this". RULED by that record, with its
 scope: a held side turned over and brought back by carrying on the same turn is the same with a sign turned.
 The author to this seat, 18:15: "Builder replied, see their work and progress", a direction. This seat's
 files of 17:33 (when the ring is in the state) and 17:36 (one ingredient), whose statements this file sharpens
 and does not import. Call 3 as this seat's tee-up of the afternoon put it: does each turning-over of a held
 distinction's side count as one crossing of a modulator's input? The archive's modulator_division, read in
 its statement only on 2026-12-03.
status: PROVED, of any states, any step and any readings. No axiom. SUPPLIED and not derived: that a step
 crosses the side; that the step done twice turns over a sign (record 104's reading, said of one step, which
 takes the two turnings to act alike). "The modulator's quarter turn" is the law of its two outputs: the first
 after a step is the second turned over, and the second after a step is the first. NOT shown: that the two
 readings are the archive's modulator cell for cell. No form of an input is typed or proposed.
statement: in words.
 1. (where_a_step_crosses_a_side_and_done_twice_turns_over_a_sign_two_readings_differ_exactly_on_the_side_and_step_by_the_quarter_turn_at_each_crossing)
    Where a step crosses a side and, done twice, turns over a sign, there are two readings that differ exactly
    where the side is drawn and that step by the quarter turn at each crossing.
 2. (where_a_step_crosses_a_side_such_two_readings_are_there_exactly_when_the_step_done_twice_turns_over_a_sign)
    Where a step crosses a side, such two readings are there exactly when the step done twice turns over some
    reading.
 3. (two_readings_that_step_by_the_quarter_turn_are_each_turned_over_by_two_steps_and_back_after_four) Two
    readings that step by the quarter turn are each turned over by two steps and are back after four.
 4. (limit_with_both_readings_turned_over_the_side_and_the_law_are_as_before) A limit. With both readings
    turned over, they differ exactly where they did and step by the quarter turn as before. So the side and
    the law do not fix which way up the two readings are.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Logic.Basic
import Mathlib.Tactic.Basic

set_option autoImplicit false

namespace APFSib.CallThree

/-- Statement 1. -/
theorem where_a_step_crosses_a_side_and_done_twice_turns_over_a_sign_two_readings_differ_exactly_on_the_side_and_step_by_the_quarter_turn_at_each_crossing
    {X : Type*} (re : X → X) (d s : X → Bool) (hd : ∀ y, d (re y) = !d y)
    (hs : ∀ y, s (re (re y)) = !s y) :
    ∃ a b : X → Bool, (∀ y, a (re y) = (!b y) ∧ b (re y) = a y) ∧ ∀ y, xor (a y) (b y) = d y := by
  refine ⟨fun y => xor (d y) (xor (s y) ((xor (d y) (xor (s y) (s (re y)))) && (xor (s y) (s (re y))))),
    fun y => xor (s y) ((xor (d y) (xor (s y) (s (re y)))) && (xor (s y) (s (re y)))),
    fun y => ⟨?_, ?_⟩, fun y => ?_⟩
  · show xor (d (re y)) (xor (s (re y)) ((xor (d (re y)) (xor (s (re y)) (s (re (re y)))))
        && (xor (s (re y)) (s (re (re y))))))
      = !(xor (s y) ((xor (d y) (xor (s y) (s (re y)))) && (xor (s y) (s (re y)))))
    rw [hd y, hs y]
    cases d y <;> cases s y <;> cases s (re y) <;> rfl
  · show xor (s (re y)) ((xor (d (re y)) (xor (s (re y)) (s (re (re y)))))
        && (xor (s (re y)) (s (re (re y)))))
      = xor (d y) (xor (s y) ((xor (d y) (xor (s y) (s (re y)))) && (xor (s y) (s (re y)))))
    rw [hd y, hs y]
    cases d y <;> cases s y <;> cases s (re y) <;> rfl
  · show xor (xor (d y) (xor (s y) ((xor (d y) (xor (s y) (s (re y)))) && (xor (s y) (s (re y))))))
        (xor (s y) ((xor (d y) (xor (s y) (s (re y)))) && (xor (s y) (s (re y))))) = d y
    cases d y <;> cases s y <;> cases s (re y) <;> rfl

/-- Statement 2. -/
theorem where_a_step_crosses_a_side_such_two_readings_are_there_exactly_when_the_step_done_twice_turns_over_a_sign
    {X : Type*} (re : X → X) (d : X → Bool) (hd : ∀ y, d (re y) = !d y) :
    (∃ a b : X → Bool, (∀ y, a (re y) = (!b y) ∧ b (re y) = a y) ∧ ∀ y, xor (a y) (b y) = d y) ↔
      ∃ s : X → Bool, ∀ y, s (re (re y)) = !s y := by
  constructor
  · rintro ⟨a, b, h, -⟩
    exact ⟨b, fun y => by rw [(h (re y)).2, (h y).1]⟩
  · rintro ⟨s, hs⟩
    exact where_a_step_crosses_a_side_and_done_twice_turns_over_a_sign_two_readings_differ_exactly_on_the_side_and_step_by_the_quarter_turn_at_each_crossing
      re d s hd hs

/-- Statement 3. -/
theorem two_readings_that_step_by_the_quarter_turn_are_each_turned_over_by_two_steps_and_back_after_four
    {X : Type*} (re : X → X) (a b : X → Bool) (h : ∀ y, a (re y) = (!b y) ∧ b (re y) = a y) (y : X) :
    a (re (re y)) = (!a y) ∧ b (re (re y)) = (!b y) ∧
      a (re (re (re (re y)))) = a y ∧ b (re (re (re (re y)))) = b y := by
  have ha : ∀ z, a (re (re z)) = !a z := fun z => by rw [(h (re z)).1, (h z).2]
  have hb : ∀ z, b (re (re z)) = !b z := fun z => by rw [(h (re z)).2, (h z).1]
  refine ⟨ha y, hb y, ?_, ?_⟩
  · rw [ha (re (re y)), ha y, Bool.not_not]
  · rw [hb (re (re y)), hb y, Bool.not_not]

/-- Statement 4, a limit. -/
theorem limit_with_both_readings_turned_over_the_side_and_the_law_are_as_before
    {X : Type*} (re : X → X) (a b : X → Bool) (h : ∀ y, a (re y) = (!b y) ∧ b (re y) = a y) (y : X) :
    ((!a (re y)) = (!(!b y)) ∧ (!b (re y)) = (!a y)) ∧ xor (!a y) (!b y) = xor (a y) (b y) := by
  refine ⟨⟨by rw [(h y).1], by rw [(h y).2]⟩, ?_⟩
  cases a y <;> cases b y <;> rfl

end APFSib.CallThree
