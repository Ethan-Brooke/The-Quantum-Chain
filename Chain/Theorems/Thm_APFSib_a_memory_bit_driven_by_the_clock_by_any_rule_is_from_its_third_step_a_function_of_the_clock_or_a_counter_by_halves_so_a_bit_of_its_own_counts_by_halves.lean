/-
APF Foundation Ledger — theorem node (Sib, counting pass 6, 2026-12-11; not gated, not reviewed)
name: APFSib_a_memory_bit_driven_by_the_clock_by_any_rule_is_from_its_third_step_a_function_of_the_clock_or_a_counter_by_halves_so_a_bit_of_its_own_counts_by_halves
title: A memory bit driven by the clock, by any rule, is from its third step a function of the clock or a counter by halves, so a bit of its own counts by halves
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 ("All right, let's find out"): why the occupant counts by halves. Built on
 counting pass 1 (Clock, HalvesTheClock, quarter, the quarter-turn theorem).
status: PROVED (standard axioms). For every rule G and every start.
statement: (1) If the clock drives a one-bit memory by any rule G, then from step 2 on either the memory is a
 function of the clock, or it turns over every two steps (counts the clock by halves); the finite heart is checked
 over all sixteen rules and four starts. (2) So if the bit is not a function of the clock from step 2 on, it counts
 by halves, and its now and next turn by the forced quarter turn of counting pass 1. (3) Both cases occur: copying
 the clock gives the first; turning over when the clock is marked gives the second.
note: Scope. This is about one bit of memory. With more memory other periods occur (a two-bit memory can count by
 quarters), so halves is forced by one bit, the least memory beyond the clock reading. Reading the occupant through
 it needs two things not proved here: that a held value is a clock reading with one bit of its own (call 43, the
 pairs, to check against the standing reading), and that the raw form is not trivial, so the bit is not a function
 of the clock.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_counting_by_halves_needs_memory_and_turns_now_and_next_by_a_quarter_and_the_square_roots_of_crossing_both_are_exactly_the_two_quarter_turns
import Definitions.Def_APFSib_ClockDrivenMemoryBitOneBitOfMemoryUpdatedFromTheClockAndItselfByAnyRule

set_option autoImplicit false

namespace APFSib.Counting

lemma driven_six (G : Bool → Bool → Bool) (x0 m0 : Bool) : driven G x0 m0 6 = driven G x0 m0 2 := by
  revert G x0 m0; decide

lemma driven_period (G : Bool → Bool → Bool) (x0 m0 : Bool) (t : ℕ) :
    driven G x0 m0 (t + 6) = driven G x0 m0 (t + 2) := by
  induction t with
  | zero => exact driven_six G x0 m0
  | succ t ih =>
    rw [show t + 1 + 6 = (t + 6) + 1 by ring, show t + 1 + 2 = (t + 2) + 1 by ring]
    change (!(driven G x0 m0 (t + 6)).1, G (driven G x0 m0 (t + 6)).1 (driven G x0 m0 (t + 6)).2) =
      (!(driven G x0 m0 (t + 2)).1, G (driven G x0 m0 (t + 2)).1 (driven G x0 m0 (t + 2)).2)
    rw [ih]

lemma driven_per (G : Bool → Bool → Bool) (x0 m0 : Bool) (q r : ℕ) :
    driven G x0 m0 (2 + 4 * q + r) = driven G x0 m0 (2 + r) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 + 4 * (q + 1) + r = (4 * q + r) + 6 by ring, driven_period, ← ih]
    congr 1; ring

/-- The finite heart: from its third step, a driven memory bit either follows its clock or turns over every two
steps, at each of the four phases. -/
lemma driven_finite :
    ∀ (G : Bool → Bool → Bool) (x0 m0 : Bool),
      (∀ r : Fin 4, (driven G x0 m0 (2 + r)).2 =
        (if (driven G x0 m0 (2 + r)).1 = (driven G x0 m0 2).1 then (driven G x0 m0 2).2
          else (driven G x0 m0 3).2)) ∨
      (∀ r : Fin 4, (driven G x0 m0 (2 + r + 2)).2 = !(driven G x0 m0 (2 + r)).2) := by
  decide

lemma eq_driven (G : Bool → Bool → Bool) (x m : ℕ → Bool) (hx : Clock x)
    (hm : ∀ t, m (t + 1) = G (x t) (m t)) : ∀ t, (x t, m t) = driven G (x 0) (m 0) t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 := congrArg Prod.fst ih; have h2 := congrArg Prod.snd ih
    simp only at h1 h2
    simp only [driven, hx t, hm t, ← h1, ← h2]

/-- **1. A one-bit memory driven by the clock, by any rule, after two steps either is a function of the clock
or counts it by halves.** -/
theorem a_memory_bit_driven_by_the_clock_is_a_function_of_it_or_counts_it_by_halves
    (G : Bool → Bool → Bool) (x m : ℕ → Bool) (hx : Clock x) (hm : ∀ t, m (t + 1) = G (x t) (m t)) :
    (∃ f : Bool → Bool, ∀ t, 2 ≤ t → m t = f (x t)) ∨ (∀ t, 2 ≤ t → m (t + 2) = !m t) := by
  have hd := eq_driven G x m hx hm
  have hmd : ∀ t, m t = (driven G (x 0) (m 0) t).2 := fun t => congrArg Prod.snd (hd t)
  have hxd : ∀ t, x t = (driven G (x 0) (m 0) t).1 := fun t => congrArg Prod.fst (hd t)
  have split : ∀ t : ℕ, 2 ≤ t → ∃ q : ℕ, ∃ r : Fin 4, t = 2 + 4 * q + (r : ℕ) := fun t ht =>
    ⟨(t - 2) / 4, ⟨(t - 2) % 4, Nat.mod_lt _ (by norm_num)⟩, by simp only; omega⟩
  rcases driven_finite G (x 0) (m 0) with h | h
  · left
    refine ⟨fun b => if b = (driven G (x 0) (m 0) 2).1 then (driven G (x 0) (m 0) 2).2
      else (driven G (x 0) (m 0) 3).2, fun t ht => ?_⟩
    obtain ⟨q, r, rfl⟩ := split t ht
    rw [hmd (2 + 4 * q + ↑r), hxd (2 + 4 * q + ↑r), driven_per]
    exact h r
  · right
    intro t ht
    obtain ⟨q, r, rfl⟩ := split t ht
    rw [hmd (2 + 4 * q + ↑r + 2), hmd (2 + 4 * q + ↑r), show 2 + 4 * q + ↑r + 2 = 2 + 4 * q + (↑r + 2) by ring,
      driven_per, driven_per, show 2 + (↑r + 2) = 2 + ↑r + 2 by ring]
    exact h r

/-- **2. So a pair of the clock and one memory bit it drives, where the bit is not, from its third step on, a
function of the clock, counts the clock by halves from its third step on; its now and next then turn by the
forced quarter turn.** -/
theorem a_pair_of_the_clock_and_a_bit_of_its_own_counts_by_halves_and_turns_by_the_quarter_turn
    (G : Bool → Bool → Bool) (x m : ℕ → Bool) (hx : Clock x) (hm : ∀ t, m (t + 1) = G (x t) (m t))
    (hown : ¬ ∃ f : Bool → Bool, ∀ t, 2 ≤ t → m t = f (x t)) :
    HalvesTheClock (fun t => m (t + 2)) ∧
      ∀ t, (m (t + 3), m (t + 4)) = quarter (m (t + 2), m (t + 3)) := by
  rcases a_memory_bit_driven_by_the_clock_is_a_function_of_it_or_counts_it_by_halves G x m hx hm with h | h
  · exact absurd h hown
  · have hh : HalvesTheClock (fun t => m (t + 2)) := fun t => by
      show m (t + 2 + 2) = !m (t + 2)
      exact h (t + 2) (by omega)
    exact ⟨hh, fun t => a_counter_by_halves_turns_now_and_next_by_a_quarter _ hh t⟩

/-- **3. Both cases occur:** a memory that copies the clock, and one that turns over when the clock is marked. -/
theorem both_cases_occur :
    (∃ f : Bool → Bool, ∀ t, 2 ≤ t → (driven (fun a _ => a) true false t).2 = f (driven (fun a _ => a) true false t).1) ∧
    (∀ t, 2 ≤ t → (driven (fun a b => xor a b) true false (t + 2)).2 = !(driven (fun a b => xor a b) true false t).2) := by
  constructor
  · rcases a_memory_bit_driven_by_the_clock_is_a_function_of_it_or_counts_it_by_halves (fun a _ => a)
      (fun t => (driven (fun a _ => a) true false t).1) (fun t => (driven (fun a _ => a) true false t).2)
      (fun t => rfl) (fun t => rfl) with h | h
    · exact h
    · exfalso; have := h 2 le_rfl; revert this; decide
  · rcases a_memory_bit_driven_by_the_clock_is_a_function_of_it_or_counts_it_by_halves (fun a b => xor a b)
      (fun t => (driven (fun a b => xor a b) true false t).1) (fun t => (driven (fun a b => xor a b) true false t).2)
      (fun t => rfl) (fun t => rfl) with h | h
    · exfalso
      obtain ⟨f, hf⟩ := h
      have h2 := hf 2 le_rfl; have h4 := hf 4 (by norm_num)
      have ex : (driven (fun a b => xor a b) true false 4).1 = (driven (fun a b => xor a b) true false 2).1 := by
        decide
      have em : (driven (fun a b => xor a b) true false 4).2 = !(driven (fun a b => xor a b) true false 2).2 := by
        decide
      rw [ex, ← h2] at h4
      rw [h4] at em
      cases hc : (driven (fun a b => xor a b) true false 2).2 <;> simp [hc] at em
    · exact h

end APFSib.Counting
