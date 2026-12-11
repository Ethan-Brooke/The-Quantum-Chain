/-
APF Foundation Ledger — theorem node (Sib, counting pass 4, 2026-12-11; not gated, not reviewed)
name: APFSib_records_of_a_counter_read_only_the_clock_its_memory_is_read_by_none_and_counting_gives_the_complex_case_not_the_real_or_the_quaternionic
title: Records of a counter read only the clock; its memory is read by none; and counting gives the complex case, not the real or the quaternionic
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 08:16 ("Yes"), to this seat's items 1 and 2 of 08:13. The author's ruling of
 2026-12-10 21:24 and 21:26 (the carrier is the raw form of the occupant; records its phase-blind shadow) and record
 153 (a record is blind to a common phase). Paper 5 Supplement v7.33, clause 21 (the finite real C*-classification).
 Built on counting pass 1.
status: PROVED (standard axioms). Of any pair of readings and any counter by halves.
statement: (1) A reading of a pair that crossing both leaves unchanged is a function of whether the two agree. (2) For
 a counter by halves, whether now and next agree is the clock. (3) So every phase-blind record of a counter's pair
 reads the clock and nothing more, and the counter's own reading is read by none. (4) On one reading nothing squares
 to crossing. (5) Any two square roots of crossing both commute; the two senses undo each other.
note: Items (1) to (3) put the modulator under last night's ruling: the record form of a counter is the clock, the
 crossing fed back; its raw form is the count, which no record reads, and that is where the quarter turn lives.
 Items (4) and (5) are the finite shape of the real, complex and quaternionic trichotomy at this level: no square root
 of crossing on one reading (not real), and no two that anticommute on a pair (not quaternionic). They are not
 clause 21's classification, which is of finite real C*-algebras.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_counting_by_halves_needs_memory_and_turns_now_and_next_by_a_quarter_and_the_square_roots_of_crossing_both_are_exactly_the_two_quarter_turns

set_option autoImplicit false

namespace APFSib.Counting

/-- **1. A phase-blind record of a pair reads only whether its two readings agree.** A reading of a pair that
crossing both leaves unchanged is a function of the agreement of the two. -/
theorem a_phase_blind_record_of_a_pair_reads_only_their_agreement :
    ∀ f : Bool × Bool → Bool, (∀ p, f (crossBoth p) = f p) →
      ∃ g : Bool → Bool, ∀ p, f p = g (p.1 == p.2) := by
  decide +kernel

/-- **2. The agreement of a counter's now and next is the clock.** -/
theorem the_agreement_of_a_counters_now_and_next_is_the_clock (o : ℕ → Bool) (ho : HalvesTheClock o) :
    Clock (fun t => (o t == o (t + 1))) := by
  intro t
  simp only [ho t]
  cases o t <;> cases o (t + 1) <;> rfl

/-- **3. So every phase-blind record of a counter's pair reads the clock and nothing more, and the counter's own
reading is read by no phase-blind record:** it is no function of the agreement. -/
theorem every_phase_blind_record_of_a_counter_reads_the_clock_and_its_memory_is_read_by_none
    (o : ℕ → Bool) (ho : HalvesTheClock o) :
    (∀ f : Bool × Bool → Bool, (∀ p, f (crossBoth p) = f p) →
      ∃ g : Bool → Bool, ∀ t, f (o t, o (t + 1)) = g (o t == o (t + 1))) ∧
    ¬ ∃ g : Bool → Bool, ∀ t, o t = g (o t == o (t + 1)) := by
  refine ⟨fun f hf => ?_, a_counter_by_halves_is_no_function_of_the_clock _ o
    (the_agreement_of_a_counters_now_and_next_is_the_clock o ho) ho⟩
  obtain ⟨g, hg⟩ := a_phase_blind_record_of_a_pair_reads_only_their_agreement f hf
  exact ⟨g, fun t => hg _⟩

/-- **4. Not real: on one reading nothing squares to crossing.** -/
theorem on_one_reading_nothing_squares_to_crossing : ∀ f : Bool → Bool, ¬ ∀ b, f (f b) = !b := by
  decide

/-- **5. Not quaternionic: any two square roots of crossing both commute.** -/
theorem any_two_square_roots_of_crossing_both_commute (f g : Bool × Bool → Bool × Bool)
    (hf : ∀ p, f (f p) = crossBoth p) (hg : ∀ p, g (g p) = crossBoth p) : ∀ p, f (g p) = g (f p) := by
  rcases (the_square_roots_of_crossing_both_are_the_two_quarter_turns f).mp hf with rfl | rfl <;>
  rcases (the_square_roots_of_crossing_both_are_the_two_quarter_turns g).mp hg with rfl | rfl <;> decide

/-- The two senses are each other's inverse. -/
theorem the_two_senses_undo_each_other : ∀ p, quarter (quarter' p) = p ∧ quarter' (quarter p) = p := by
  decide

end APFSib.Counting
