/-
APF Foundation Ledger — theorem node (Sib, counting pass 1, 2026-12-11; not gated, not reviewed)
name: APFSib_Spencer_Browns_modulator_is_a_counter_by_halves_of_the_crossing_fed_back_so_its_output_needs_memory_and_its_quarter_turn_is_forced_up_to_sense
title: Spencer-Brown's modulator is a counter by halves of the crossing fed back, so its output needs memory and its quarter turn is forced up to sense
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 07:48 ("Been thinking about the Spencer brown modulator. Let's derive it from
 first principals."). Laws of Form, Chapter 11: E3 (the crossing fed back), the modulator E4, and p. 65 ("counting
 is the contrary of remembering"); Chapter 11 is in the basement (ruling of 26 November).
status: PROVED (standard axioms). Of the basement's eight-marker modulator (eightStep), settled at unmarked input, held at
 least four moves between samples.
statement: (7) The wave put into the modulator, read at its samples, is the clock. (8) The modulator's output gate is a counter
 by halves of it (the builder's theorem of 25 November, part 2). (9) So its output is no function of its input, and
 its output now and next turn by the quarter turn at every sample.
note: What is derived and what is not. Derived: that anything counting the crossing fed back by halves remembers, and
 steps by a quarter turn forced up to sense; and that Spencer-Brown's circuit is such a counter. Not derived: that
 the occupant counts by halves. On the chain that rests on the rulings that place the modulator under the ring
 (Chapter 11 in the basement; record 122; record 144).
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_counting_by_halves_needs_memory_and_turns_now_and_next_by_a_quarter_and_the_square_roots_of_crossing_both_are_exactly_the_two_quarter_turns
import Theorems.Thm_APFPaper5_K1_Spencer_Browns_modulator_steps_its_two_outputs_by_the_quarter_turn_his_crossing_fed_back_is_one_distinction_turned_over_and_his_memory_settles

set_option autoImplicit false

namespace APFSib.Counting

open LawsOfForm

/-- **7.** The wave put into Spencer-Brown's modulator, read at its samples, is the crossing fed back. -/
theorem the_modulators_input_at_its_samples_is_the_clock : Clock (fun k => decide (k % 2 = 0)) := by
  intro t
  by_cases h : t % 2 = 0
  · have : ¬ (t + 1) % 2 = 0 := by omega
    simp [h, this]
  · have : (t + 1) % 2 = 0 := by omega
    simp [h, this]

/-- **8. Spencer-Brown's eight-marker modulator is a counter by halves of it:** read at its samples, its output
gate turns over once in every two. -/
theorem Spencer_Browns_modulator_is_a_counter_by_halves (hold : Nat) (hh : 4 ≤ hold) (s : Fin 8 → Bool)
    (hs : eightStep false s = s) : HalvesTheClock (fun k => sampledTrace eightStep hold s k 3) := fun k =>
  (APFPaper5.K1.one_whole_wave_turns_both_outputs_over_and_two_whole_waves_bring_them_back hold hh s hs k).2.1.1

/-- **9.** So its output is no function of its input (it remembers), and its output now and next turn by the
quarter turn at every sample. -/
theorem Spencer_Browns_modulator_remembers_and_turns_by_a_quarter (hold : Nat) (hh : 4 ≤ hold)
    (s : Fin 8 → Bool) (hs : eightStep false s = s) :
    (¬ ∃ f : Bool → Bool, ∀ k, sampledTrace eightStep hold s k 3 = f (decide (k % 2 = 0))) ∧
    ∀ k, (sampledTrace eightStep hold s (k + 1) 3, sampledTrace eightStep hold s (k + 2) 3) =
      quarter (sampledTrace eightStep hold s k 3, sampledTrace eightStep hold s (k + 1) 3) :=
  ⟨a_counter_by_halves_is_no_function_of_the_clock _ _ the_modulators_input_at_its_samples_is_the_clock
      (Spencer_Browns_modulator_is_a_counter_by_halves hold hh s hs),
    a_counter_by_halves_turns_now_and_next_by_a_quarter _ (Spencer_Browns_modulator_is_a_counter_by_halves hold hh s hs)⟩

end APFSib.Counting
