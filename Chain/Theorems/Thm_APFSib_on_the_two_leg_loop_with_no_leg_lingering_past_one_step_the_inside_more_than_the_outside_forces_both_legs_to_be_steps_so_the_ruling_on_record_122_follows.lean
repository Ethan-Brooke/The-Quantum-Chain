/-
APF Foundation Ledger — theorem node (Sib, counting pass 14, 2026-12-11; not gated, not reviewed)
name: APFSib_on_the_two_leg_loop_with_no_leg_lingering_past_one_step_the_inside_more_than_the_outside_forces_both_legs_to_be_steps_so_the_ruling_on_record_122_follows
title: On the two-leg loop, with no leg lingering past one step, the inside being more than the outside forces both legs to be steps, so the ruling on record 122 follows
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 10:02 ("can we derive the ruling?"), on the ruling of 10:01: record 122 part 2
 read as "the re-entry is a step, as the crossing is". Built on counting pass 13.
status: PROVED (standard axioms).
statement: (0) The re-entering mark has no instant value: no value is its own crossing. (1) On the loop of two
 legs, the mark (the outside reads the inside crossed) and the re-entry (the inside reads the outside as it is),
 each taking no step or one: if the inside is not, from some step on, a function of the outside, both legs take a
 step. Both instant is impossible by (0); one instant leg makes the inside a function of the outside. (2) With both
 legs a step, the inside is, from no step on, a function of the outside.
note: What it does to the ruling. The ruling's content (each leg a step) is a theorem of three things: (b) the loop
 has two legs, the mark's two sides (MSG 350, put as the calculus's own, with the Auditor); (c) no leg lingers past
 one step, one step leads to the next (a bound, weaker than the ruling); (d) the inside is more than the outside.
 (d) is offered as a reading of the ruling of 10 December, the carrier is the raw form and records read its
 phase-blind shadow: records read the form from outside, its value, and the raw form has more than that. Whether
 (d) is that ruling's content, and whether (c) is in the inputs, is the author's to say. A leg that lingers two
 steps is a third place on the loop, which counting pass 13 item 5 shows counts by thirds.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_re_entering_mark_read_on_its_two_sides_with_each_leg_one_step_steps_by_the_knock_one_crossing_on_the_loop_gives_the_square_root_a_third_leg_does_not

import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

namespace APFSib.ReEntryInSteps

/-- **0. The re-entering mark has no instant value:** no value is its own crossing. -/
theorem the_re_entering_mark_has_no_instant_value : ¬ ∃ b : Bool, b = !b := by decide

/-- **1. On the loop of two legs, each taking no step or one, if the inside is not from some step on a function of
the outside, then both legs take a step.** Leg one is the mark: the outside reads the inside crossed. Leg two is the
re-entry: the inside reads the outside as it is. -/
theorem if_the_inside_is_more_than_the_outside_both_legs_take_a_step (d₁ d₂ : Bool) (o n : ℕ → Bool)
    (hmark : ∀ t, o (t + (if d₁ then 1 else 0)) = !n t) (hwire : ∀ t, n (t + (if d₂ then 1 else 0)) = o t)
    (hmore : ¬ ∃ f : Bool → Bool, ∃ s, ∀ t, s ≤ t → n t = f (o t)) :
    d₁ = true ∧ d₂ = true := by
  cases d₁ <;> cases d₂
  · exfalso
    have h1 := hmark 0; have h2 := hwire 0
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h1 h2
    rw [h2] at h1
    revert h1; cases o 0 <;> decide
  · exfalso; apply hmore
    refine ⟨fun b => !b, 0, fun t _ => ?_⟩
    have h1 := hmark t
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h1
    rw [h1]; cases n t <;> rfl
  · exfalso; apply hmore
    refine ⟨id, 0, fun t _ => ?_⟩
    have h2 := hwire t
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h2
    exact h2
  · exact ⟨rfl, rfl⟩

/-- **2. And with both legs taking a step, the inside is, from no step on, a function of the outside.** -/
theorem with_both_legs_a_step_the_inside_is_more_than_the_outside (o n : ℕ → Bool)
    (hmark : ∀ t, o (t + 1) = !n t) (hwire : ∀ t, n (t + 1) = o t) :
    ¬ ∃ f : Bool → Bool, ∃ s, ∀ t, s ≤ t → n t = f (o t) := by
  rintro ⟨f, s, hf⟩
  have e1 : o (s + 1) = !n s := hmark s
  have e2 : n (s + 1) = o s := hwire s
  have e3 : o (s + 2) = !o s := by rw [show s + 2 = (s + 1) + 1 by rfl, hmark, e2]
  have e4 : n (s + 2) = !n s := by rw [show s + 2 = (s + 1) + 1 by rfl, hwire, e1]
  have e5 : o (s + 3) = n s := by rw [show s + 3 = (s + 2) + 1 by rfl, hmark, e4, Bool.not_not]
  have e6 : n (s + 3) = !o s := by rw [show s + 3 = (s + 2) + 1 by rfl, hwire, e3]
  have f0 := hf s (Nat.le_refl s)
  have f1 := hf (s + 1) (by omega)
  have f3 := hf (s + 3) (by omega)
  rw [e1, e2] at f1
  rw [e5, e6] at f3
  revert f0 f1 f3
  generalize o s = a; generalize n s = b
  clear hf e1 e2 e3 e4 e5 e6 hmark hwire
  revert f a b; decide

end APFSib.ReEntryInSteps
