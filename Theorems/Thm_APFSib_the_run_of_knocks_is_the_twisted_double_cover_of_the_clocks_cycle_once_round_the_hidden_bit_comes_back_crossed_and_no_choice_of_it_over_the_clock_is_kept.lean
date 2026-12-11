/-
APF Foundation Ledger — theorem node (Sib, counting pass 8, 2026-12-11; not gated, not reviewed)
name: APFSib_the_run_of_knocks_is_the_twisted_double_cover_of_the_clocks_cycle_once_round_the_hidden_bit_comes_back_crossed_and_no_choice_of_it_over_the_clock_is_kept
title: The run of knocks is the twisted double cover of the clock's cycle: once round, the hidden bit comes back crossed, and no choice of it over the clock is kept
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 08:46 ("two outputs one for raw form and one for fixed form? is this the mobius
 strip?") and 08:47 ("yes"). Built on the master's knock (record 122) and counting pass 7.
status: PROVED (standard axioms). Of every start.
statement: (1) Two knocks, once round the clock's cycle, bring the clock reading back and the hidden bit (the second
 output) back crossed; four bring everything back. (2) So over each clock reading the run passes two different
 states: period four over a clock of period two. (3) No choice of one hidden-bit value over each clock reading is
 carried to itself by the knock. (4) The four held values are one run.
note: The shape matched. On general knowledge, a double cover of a cycle with monodromy the crossing and no section
 is the twisted double cover, the edge of a Möbius strip running twice round its core; the same shape gives a
 spinor its period of two full turns. Nothing here is topology or a spinor; the matching is said, not proved. Item 3
 is the hold's form of pass 7 item 2, and a sibling of row APFB06's odd loop that leaves no section, which is about
 a supplied ring and is not imported. Which output is raw: neither alone. Under pass 7 item 4 the agreement is the
 most that a reading of the displayed pair invariant under crossing both outputs (two knocks) can see, at most a
 function of the agreement (pass 4, an upper bound; acquisition not claimed) and the second output is the part no
 record reads.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_hold_is_a_clock_with_a_bit_of_its_own_along_a_run_of_knocks_the_agreement_is_a_clock_driving_the_second_output_and_a_clock_with_a_bit_of_its_own_is_a_run_of_knocks

set_option autoImplicit false

namespace APFSib.Counting

open APFPaper5.K2.RunOfKnocks

lemma knock_iter_add_two (p : Bool × Bool) (t : ℕ) : knock^[t + 2] p = knock (knock (knock^[t] p)) := by
  rw [show t + 2 = (t + 1) + 1 by rfl, knock_iter_succ, knock_iter_succ]

/-- **1. The monodromy is the crossing.** Once round the clock's cycle (two knocks) the clock reading comes back and
the hidden bit comes back crossed; twice round (four knocks) everything comes back. -/
theorem once_round_the_clock_the_hidden_bit_comes_back_crossed_and_twice_round_it_comes_back
    (p : Bool × Bool) (t : ℕ) :
    xor (knock^[t + 2] p).1 (knock^[t + 2] p).2 = xor (knock^[t] p).1 (knock^[t] p).2 ∧
      (knock^[t + 2] p).2 = !(knock^[t] p).2 ∧ knock^[t + 4] p = knock^[t] p := by
  refine ⟨?_, ?_, ?_⟩
  · rw [knock_iter_add_two]; generalize knock^[t] p = q; rcases q with ⟨a, b⟩; cases a <;> cases b <;> rfl
  · rw [knock_iter_add_two]; generalize knock^[t] p = q; rcases q with ⟨a, b⟩; cases a <;> cases b <;> rfl
  · rw [show t + 4 = (t + 2) + 2 by rfl, knock_iter_add_two, knock_iter_add_two]
    generalize knock^[t] p = q; rcases q with ⟨a, b⟩; cases a <;> cases b <;> rfl

/-- **2. A double cover.** Over each step's clock reading the run passes two different states, two knocks apart:
the run has period four over a clock of period two. -/
theorem the_run_of_knocks_double_covers_the_clocks_cycle (p : Bool × Bool) (t : ℕ) :
    knock^[t + 2] p ≠ knock^[t] p ∧
      xor (knock^[t + 2] p).1 (knock^[t + 2] p).2 = xor (knock^[t] p).1 (knock^[t] p).2 := by
  obtain ⟨h1, h2, -⟩ := once_round_the_clock_the_hidden_bit_comes_back_crossed_and_twice_round_it_comes_back p t
  refine ⟨fun h => ?_, h1⟩
  rw [h] at h2
  cases hb : (knock^[t] p).2 <;> simp [hb] at h2

/-- **3. No section.** No choice of one hidden-bit value over each clock reading is carried to itself by the knock:
the double cover is the twisted one, the edge of a Möbius strip. -/
theorem no_choice_of_the_hidden_bit_over_the_clock_is_kept_by_the_knock :
    ¬ ∃ σ : Bool → Bool, ∀ q : Bool × Bool,
      q.2 = σ (xor q.1 q.2) → (knock q).2 = σ (xor (knock q).1 (knock q).2) := by
  decide

/-- **4. The four held values are one run.** Every pair is reached from every pair by some knocks. -/
theorem every_pair_is_reached_from_every_pair_by_at_most_three_knocks :
    ∀ p q : Bool × Bool, ∃ n : Fin 4, knock^[n] p = q := by
  decide

end APFSib.Counting
