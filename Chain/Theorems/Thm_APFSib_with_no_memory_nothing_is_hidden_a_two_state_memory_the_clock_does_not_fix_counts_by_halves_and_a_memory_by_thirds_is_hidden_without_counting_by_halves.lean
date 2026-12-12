/-
APF Foundation Ledger — theorem node (Sib, counting pass 9, 2026-12-11; not gated, not reviewed)
name: APFSib_with_no_memory_nothing_is_hidden_a_two_state_memory_the_clock_does_not_fix_counts_by_halves_and_a_memory_by_thirds_is_hidden_without_counting_by_halves
title: With no memory nothing is hidden; a two-state memory the clock does not fix counts by halves; a memory by thirds is hidden without counting by halves
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 08:51 ("yes"), on this seat's candidate route of 08:50: derive record 122's
 two outputs from the raw form exceeding its shadow and a least-memory principle. Built on counting pass 6.
status: PROVED (standard axioms).
statement: (1) With a memory of at most one state beside the clock, the memory is a function of the clock: nothing
 is hidden. (2) With a memory of exactly two states that the clock drives and does not fix, the memory counts by
 halves. (3) A memory the clock does not fix need not count by halves: a three-state memory stepping on regardless
 of the clock is from no step on a function of it, and no non-constant two-way split of its states is kept by its
 step.
note: Re-headed 2026-12-11 on the author's word of 09:25 ("lets get this all cleaned up"); statements and proofs
 unchanged; the old copy is kept in this packet's Old/. This pass first concluded that two outputs need a
 least-memory premise. Counting pass 10 withdraws that conclusion: a step that is a square root of a crossing fixing
 nothing runs as knocks on two outputs, with no size assumed, and item 3's memory by thirds has no such crossing
 (pass 10, item 4). Item 3 stays as the control: a hidden part alone does not give halves.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_memory_bit_driven_by_the_clock_by_any_rule_is_from_its_third_step_a_function_of_the_clock_or_a_counter_by_halves_so_a_bit_of_its_own_counts_by_halves
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Defs

set_option autoImplicit false

namespace APFSib.Counting

/-- **1. With no memory beside the clock (a memory of at most one state), the memory is a function of the clock:
the raw form is its shadow.** -/
theorem with_no_memory_beside_the_clock_nothing_is_hidden_from_it
    {M : Type} [Subsingleton M] (m : ℕ → M) (x : ℕ → Bool) :
    ∃ f : Bool → M, ∀ t, m t = f (x t) :=
  ⟨fun _ => m 0, fun _ => Subsingleton.elim _ _⟩

/-- **2. With a memory of exactly two states that the clock drives and does not fix, the memory counts by halves.** -/
theorem a_two_state_memory_the_clock_does_not_fix_counts_by_halves
    {M : Type} (e : M ≃ Bool) (G : Bool → M → M) (x : ℕ → Bool) (m : ℕ → M) (hx : Clock x)
    (hm : ∀ t, m (t + 1) = G (x t) (m t))
    (hown : ¬ ∃ f : Bool → M, ∀ t, 2 ≤ t → m t = f (x t)) :
    ∀ t, 2 ≤ t → e (m (t + 2)) = !e (m t) := by
  have hm' : ∀ t, e (m (t + 1)) = (fun a b => e (G a (e.symm b))) (x t) (e (m t)) := by
    intro t; simp [hm t]
  rcases a_memory_bit_driven_by_the_clock_is_a_function_of_it_or_counts_it_by_halves
      (fun a b => e (G a (e.symm b))) x (fun t => e (m t)) hx hm' with ⟨f, hf⟩ | h
  · exact absurd ⟨fun b => e.symm (f b), fun t ht => by show m t = e.symm (f (x t)); rw [← hf t ht]; simp⟩ hown
  · exact h

/-- **3. A memory the clock does not fix need not count by halves.** A three-state memory that steps on regardless
of the clock is, from no step on, a function of the clock, and has no one-bit reading that its step carries:
no non-constant two-way split of its states that the step keeps. -/
theorem a_hidden_memory_need_not_count_by_halves :
    (∀ s : ℕ, ¬ ∃ f : Bool → ZMod 3, ∀ t, s ≤ t → (t : ZMod 3) = f (decide (t % 2 = 0))) ∧
    ¬ ∃ q : ZMod 3 → Bool, (∃ a b, q a ≠ q b) ∧ ∀ a b, q a = q b → q (a + 1) = q (b + 1) := by
  constructor
  · rintro s ⟨f, hf⟩
    have h0 := hf (2 * s) (by omega)
    have h4 := hf (2 * s + 2) (by omega)
    have e1 : decide ((2 * s + 2) % 2 = 0) = decide ((2 * s) % 2 = 0) := by simp
    rw [e1, ← h0] at h4
    push_cast at h4
    exact absurd (add_eq_left.mp h4) (by decide)
  · decide

end APFSib.Counting
