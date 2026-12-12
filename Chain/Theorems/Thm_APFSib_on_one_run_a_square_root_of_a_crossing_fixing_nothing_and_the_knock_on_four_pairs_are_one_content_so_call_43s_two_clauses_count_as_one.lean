/-
APF Foundation Ledger — theorem node (Sib, counting pass 11, 2026-12-11; not gated, not reviewed)
name: APFSib_on_one_run_a_square_root_of_a_crossing_fixing_nothing_and_the_knock_on_four_pairs_are_one_content_so_call_43s_two_clauses_count_as_one
title: On one run, a square root of a crossing fixing nothing and the knock on four pairs are one content, so call 43's two clauses count as one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 09:25 ("yes, lets get this all cleaned up and ready to go in... lets look for
 more opportunities here as well"). Built on counting pass 10 and the master's knock (record 122).
status: PROVED (standard axioms). Of any type of held values with closure; no size assumed.
statement: With closure (every held value reached by the run from one value), the step has a crossing that is its
 own undoing, fixes no value and is the step done twice, exactly when reading the held values as pairs carries the
 step to the knock.
note: What it gives the count. Call 43 is ruled in two clauses (record 127): the held values are the four pairs of
 BF; the knock is its square root of negation. On one run they are one content, both ways, so under record 147 they
 count as one item wherever the ends consume either. With counting pass 7 the same content is the clock with a bit
 of its own; with counting pass 1 item 5, on two outputs the square root is the knock up to sense.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_step_that_is_a_square_root_of_a_crossing_fixing_nothing_runs_as_knocks_on_two_outputs_and_with_closure_the_held_values_are_the_four_pairs

set_option autoImplicit false

namespace APFSib.SquareRoot

open APFPaper5.K2.RunOfKnocks

variable {H : Type} (S : H → H)

/-- **1. On one run, a step that is a square root of a crossing fixing nothing, and a step that is the knock on four
pairs, are one content.** With closure, the step has such a crossing exactly when reading the held values as pairs
carries it to the knock. -/
theorem on_one_run_a_square_root_of_a_crossing_fixing_nothing_and_the_knock_on_four_pairs_are_one
    (a : H) (hclos : ∀ h, ∃ n : ℕ, S^[n] a = h) :
    (∃ C : H → H, (∀ h, C (C h) = h) ∧ (∀ h, C h ≠ h) ∧ ∀ h, S (S h) = C h) ↔
      ∃ e : H ≃ Bool × Bool, ∀ h, e (S h) = knock (e h) := by
  constructor
  · rintro ⟨C, hC2, hCfree, hS⟩
    exact with_closure_the_held_values_are_the_four_pairs_and_the_step_is_the_knock S C hC2 hCfree hS a hclos
  · rintro ⟨e, he⟩
    refine ⟨fun h => e.symm (!(e h).1, !(e h).2), fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simp only [Equiv.apply_symm_apply, Bool.not_not]
      rw [show ((e h).1, (e h).2) = e h from rfl, Equiv.symm_apply_apply]
    · intro hh
      have := congrArg e hh
      rw [Equiv.apply_symm_apply] at this
      revert this
      generalize e h = p
      rcases p with ⟨p1, p2⟩
      cases p1 <;> cases p2 <;> decide
    · apply e.injective
      rw [Equiv.apply_symm_apply, he, he]
      generalize e h = p
      rcases p with ⟨p1, p2⟩
      cases p1 <;> cases p2 <;> rfl

end APFSib.SquareRoot
