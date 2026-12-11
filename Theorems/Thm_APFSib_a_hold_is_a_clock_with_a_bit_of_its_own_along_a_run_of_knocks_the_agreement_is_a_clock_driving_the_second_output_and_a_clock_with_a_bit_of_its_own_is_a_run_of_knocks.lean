/-
APF Foundation Ledger — theorem node (Sib, counting pass 7, 2026-12-11; not gated, not reviewed)
name: APFSib_a_hold_is_a_clock_with_a_bit_of_its_own_along_a_run_of_knocks_the_agreement_is_a_clock_driving_the_second_output_and_a_clock_with_a_bit_of_its_own_is_a_run_of_knocks
title: A hold is a clock with a bit of its own: along a run of knocks the agreement is a clock driving the second output, and a clock with a bit of its own is a run of knocks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 08:39 ("Good proceed"), on premise (a) of MSG 343. Built on the master's knock
 and IsRunOfKnocks (record 122: a hold is a run of knocks on a place's two outputs) and counting pass 6.
status: PROVED (standard axioms). For every start and every rule.
statement: (1) Along any run of knocks the agreement of the two outputs is a clock, and the second output is a bit
 it drives by the rule xor. (2) On a run of knocks the second output is, from no step on, a function of the
 agreement. (3) Conversely, a clock with a bit of its own is, from its third step, a run of knocks on the pair (the
 bit's next value, the bit now). (4) Reading a pair as (agreement, second output) is its own inverse.
note: What it does to MSG 343. Premise (a), a held value is a clock reading with one bit of its own, is a theorem
 of record 122: the agreement is all that a reading of the displayed pair invariant under crossing both outputs (two
 knocks) can read, at most a function of the agreement (counting pass 4: an upper bound, from record 153's own
 text; that a record is acquired is not claimed, Auditor 066, 068) and the second output is the bit. Premise
 (b), the bit is not a function of the clock, is a theorem too, item 2. So the occupant counts by halves, and its
 quarter turn is forced up to sense, on record 122 alone, with no new input. What stays: that a hold has two
 outputs is record 122's, not derived here; and many places are not treated.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_memory_bit_driven_by_the_clock_by_any_rule_is_from_its_third_step_a_function_of_the_clock_or_a_counter_by_halves_so_a_bit_of_its_own_counts_by_halves
import Definitions.Def_APFPaper5_K2_AHoldIsARunOfKnocksTheKnockOnAPlacesTwoOutputsDoneSomeNumberOfTimes

set_option autoImplicit false

namespace APFSib.Counting

open APFPaper5.K2.RunOfKnocks

lemma knock_iter_succ (p : Bool × Bool) (t : ℕ) : knock^[t + 1] p = knock (knock^[t] p) :=
  Function.iterate_succ_apply' knock t p

/-- **1. Along any run of knocks, the agreement of the two outputs is a clock, and the second output is a bit
driven by it: its next value is the clock's reading crossed with it (the rule xor).** -/
theorem along_a_run_of_knocks_the_agreement_is_a_clock_and_the_second_output_is_a_bit_it_drives
    (p : Bool × Bool) :
    Clock (fun t => xor (knock^[t] p).1 (knock^[t] p).2) ∧
      ∀ t, (knock^[t + 1] p).2 = xor (xor (knock^[t] p).1 (knock^[t] p).2) (knock^[t] p).2 := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · show xor (knock^[t + 1] p).1 (knock^[t + 1] p).2 = !xor (knock^[t] p).1 (knock^[t] p).2
    rw [knock_iter_succ]
    generalize knock^[t] p = q
    rcases q with ⟨a, b⟩
    cases a <;> cases b <;> rfl
  · rw [knock_iter_succ]
    generalize knock^[t] p = q
    rcases q with ⟨a, b⟩
    cases a <;> cases b <;> rfl

/-- **2. On a run of knocks the second output is never, from any step on, a function of the agreement: it is a
bit of its own.** -/
theorem on_a_run_of_knocks_the_second_output_is_not_a_function_of_the_agreement
    (p : Bool × Bool) (s : ℕ) :
    ¬ ∃ f : Bool → Bool, ∀ t, s ≤ t → (knock^[t] p).2 = f (xor (knock^[t] p).1 (knock^[t] p).2) := by
  rintro ⟨f, hf⟩
  have h0 := hf s le_rfl
  have h2 := hf (s + 2) (by omega)
  rw [show s + 2 = (s + 1) + 1 by rfl, knock_iter_succ, knock_iter_succ] at h2
  revert h0 h2
  generalize knock^[s] p = q
  rcases q with ⟨a, b⟩
  cases a <;> cases b <;> simp [knock]

/-- **3. Conversely, a clock with a bit of its own is, from its third step, a run of knocks on the pair (the
bit's next value, the bit now).** -/
theorem a_clock_with_a_bit_of_its_own_is_from_its_third_step_a_run_of_knocks
    (G : Bool → Bool → Bool) (x m : ℕ → Bool) (hx : Clock x) (hm : ∀ t, m (t + 1) = G (x t) (m t))
    (hown : ¬ ∃ f : Bool → Bool, ∀ t, 2 ≤ t → m t = f (x t)) :
    ∀ k, (m (k + 3), m (k + 2)) = knock^[k] (m 3, m 2) := by
  have hh := (a_pair_of_the_clock_and_a_bit_of_its_own_counts_by_halves_and_turns_by_the_quarter_turn
    G x m hx hm hown).1
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [knock_iter_succ, ← ih]
    have h := hh k
    simp only at h
    simp only [knock, show k + 1 + 3 = k + 2 + 2 by ring, h, show k + 1 + 2 = k + 3 by ring]

/-- **4. Reading a pair as (its agreement, its second output) loses nothing: the reading is its own inverse.** -/
theorem reading_a_pair_as_its_agreement_and_second_output_is_its_own_inverse (p : Bool × Bool) :
    (xor (xor p.1 p.2) p.2, p.2) = p := by
  rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

end APFSib.Counting
