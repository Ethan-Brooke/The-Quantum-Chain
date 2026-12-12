/-
APF Foundation Ledger — theorem node (Sib, counting pass 13, 2026-12-11; not gated, not reviewed)
name: APFSib_the_re_entering_mark_read_on_its_two_sides_with_each_leg_one_step_steps_by_the_knock_one_crossing_on_the_loop_gives_the_square_root_a_third_leg_does_not
title: The re-entering mark, read on its two sides with each leg one step, steps by the knock; one crossing on the loop gives the square root, a third leg does not
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 09:55 ("how will we derive 43?") and 09:57 ("this is the way, doesn't it combine
 with composure - one step leads to the next?"), on this seat's route of re-entry with a delay. Built on the master's
 knock (record 122).
status: PROVED (standard axioms).
statement: (1) Read the form that re-enters its own mark on the mark's two sides, outside and inside, with each leg
 of the loop taking one step: the outside reads the inside crossed (the mark), the inside reads the outside as it is
 (the re-entry). Then the pair steps by the knock. (2) So the step is a square root of a crossing that is its own
 undoing and fixes nothing. (3) Of the four ways two places can each read the other one step back, with or without
 crossing, exactly those with one crossing on the loop give such a square root. (4) With the re-entry instant, the
 form is the clock and nothing is hidden. (5) With a third leg on the loop, a place that is neither side of the
 mark, there is no such square root: the run counts by thirds.
note: What it does to call 43. The square root of negation is the re-entering mark with one step leading to the
 next: one leg through the mark, crossed, and one leg back by re-entry, as it is, each a step. The two outputs are
 the mark's two sides; the delay of two is the two legs; one crossing is the one mark. Pass 9's thirds are a loop
 with a third leg; the clock is a loop whose re-entry takes no step. What stays as content: that each leg is a step
 (the re-entry is not instant), and that the loop passes no place but the mark's two sides. The first is a reading
 of record 122 part 2 ("a hold is the occupant's own step of re-entry") as: the re-entry is a step, as the crossing
 is. The second is the calculus's own (a distinction has two sides; re-entry adds no place). Neither is ruled in
 these words; the author rules whether record 122 part 2 so read carries call 43.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper5_K2_AHoldIsARunOfKnocksTheKnockOnAPlacesTwoOutputsDoneSomeNumberOfTimes
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false

namespace APFSib.ReEntryInSteps

open APFPaper5.K2.RunOfKnocks

/-- **1. The form that re-enters its own mark, read on the mark's two sides with each leg of the loop taking one step,
steps by the knock.** The outside reads the inside crossed (the mark); the inside reads the outside as it is (the
re-entry). -/
theorem the_re_entering_mark_with_each_leg_one_step_steps_by_the_knock
    (o n : ℕ → Bool) (hmark : ∀ t, o (t + 1) = !n t) (hwire : ∀ t, n (t + 1) = o t) :
    ∀ t, (o (t + 1), n (t + 1)) = knock (o t, n t) := by
  intro t; rw [hmark, hwire]; rfl

/-- **2. So its step is a square root of a crossing that is its own undoing and fixes nothing.** -/
theorem so_its_step_is_a_square_root_of_a_crossing_that_fixes_nothing :
    (∀ p : Bool × Bool, knock (knock p) = (!p.1, !p.2)) ∧ (∀ p : Bool × Bool, (!p.1, !p.2) ≠ p) := by
  constructor <;> rintro ⟨a, b⟩ <;> cases a <;> cases b <;> decide

/-- **3. Of the four ways two places can each read the other one step back, with or without crossing, exactly the
one with one crossing on the loop is a square root of a crossing that is its own undoing and fixes nothing.** -/
theorem of_two_places_reading_each_other_exactly_one_crossing_on_the_loop_gives_the_square_root (c₁ c₂ : Bool) :
    (∃ C : Bool × Bool → Bool × Bool, (∀ h, C (C h) = h) ∧ (∀ h, C h ≠ h) ∧
      ∀ h : Bool × Bool, (fun p : Bool × Bool => (xor c₁ p.2, xor c₂ p.1))
        ((fun p : Bool × Bool => (xor c₁ p.2, xor c₂ p.1)) h) = C h) ↔ xor c₁ c₂ = true := by
  constructor
  · rintro ⟨C, -, hCfree, hS⟩
    have h0 := hCfree (false, false)
    rw [← hS] at h0
    revert h0; cases c₁ <;> cases c₂ <;> decide
  · intro h
    refine ⟨fun p => (!p.1, !p.2), fun p => by simp, fun p => by rcases p with ⟨a, b⟩; cases a <;> cases b <;> decide,
      fun p => ?_⟩
    rcases p with ⟨a, b⟩
    revert h; cases c₁ <;> cases c₂ <;> cases a <;> cases b <;> decide

/-- **4. With the re-entry instant (the inside is the outside), the form is the clock and nothing is hidden.** -/
theorem with_the_re_entry_instant_the_form_is_the_clock_and_nothing_is_hidden
    (o n : ℕ → Bool) (hmark : ∀ t, o (t + 1) = !n t) (hinst : ∀ t, n t = o t) :
    (∀ t, o (t + 1) = !o t) ∧ ∃ f : Bool → Bool, ∀ t, n t = f (o t) :=
  ⟨fun t => by rw [hmark, hinst], ⟨id, hinst⟩⟩

/-- **5. With a third leg on the loop (the re-entry passing a place that is neither side of the mark), the step is
not a square root of any crossing that is its own undoing and fixes nothing:** its run counts by thirds. -/
theorem with_a_third_leg_on_the_loop_there_is_no_square_root :
    ¬ ∃ C : Bool × Bool × Bool → Bool × Bool × Bool, (∀ h, C (C h) = h) ∧ (∀ h, C h ≠ h) ∧
      ∀ h : Bool × Bool × Bool, (fun p : Bool × Bool × Bool => (!p.2.2, p.1, p.2.1))
        ((fun p : Bool × Bool × Bool => (!p.2.2, p.1, p.2.1)) h) = C h := by
  rintro ⟨C, hC2, -, hS⟩
  have := hC2 (false, false, false)
  rw [← hS (false, false, false), ← hS] at this
  revert this; decide

end APFSib.ReEntryInSteps
