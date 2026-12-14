/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-13, pass 704; research, record 196)
name: APFOne_read_on_the_signs_of_the_two_parts_of_a_held_number_off_both_axes_the_knock_as_i_gives_B_Q_and_the_halving_mark
title: Read on the signs of the two parts of a held number lying off both axes, the knock as i gives B, Q and A's third
 clause: two marks that read those signs read the four held states in quarter turns, and the first changes at every
 second knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-13 19:02 Pacific: "Yes - let's get the other conditions into lean also,
 and audit the reading". Built on Sib's definitions of row 1527 and on row 1539.
status: PROVED (standard axioms).
statement: in words. A held number is a pair of whole numbers (x, y), its two parts; the knock takes it to (-y, x),
 multiplication by i. A number lies off both axes when neither part is nought.
 1. The knock keeps a number off both axes.
 2. Off both axes, the knock turns the signs of the two parts a quarter: the sign of the first part becomes the other
    sign of the second, and the sign of the second becomes the sign of the first.
 3. So if a network's held states h 0 to h 3 carry held numbers knocked one to the next, the first lying off both
    axes, and mark p reads the sign of the first part and mark q the sign of the second, then p and q read the four
    held states (B) in quarter turns (Q), and p changes at every second knock (A's third clause).
 4. A unit, 1, i, -1 or -i, taken times 1 + i lies off both axes, so 3 holds for it.
note: What 3 asks beyond the knock as i (rows 415 and 416, record 180) is that the two reading marks read the signs of
 the two parts of a held number that lies off both axes. That is a reading, put to the author; it is not derived
 here. With p reading the first part, the turn is the one E4 shows on marks 3 and 7 (row 1539, the second way); with
 the order of the outputs swapped it is the other way (row 1539 statement 3), and the order is the one the occupant
 reads its outputs in (FOUNDATION_INPUTS 2026-12-13.1). Research row: not an installed count change (record 196). No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No
 claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_NetworksOfMarksWhatTheChainAsksOfARingAndTheCountsTwoKnocksOn
import Theorems.Thm_APFOne_two_marks_read_the_held_states_in_quarter_turns_exactly_when_the_knock_turns_their_pair_a_quarter_so_B_Q_and_the_halving_mark_are_the_knock_read_as_i

set_option autoImplicit false

open APFSib.EightMarks

namespace APFOne.TheRingsConditions

/-- 1. The knock keeps a number off both axes. -/
theorem the_knock_keeps_a_number_off_both_axes (z : ℤ × ℤ) (hz : z.1 ≠ 0 ∧ z.2 ≠ 0) :
    (-z.2) ≠ 0 ∧ z.1 ≠ 0 :=
  ⟨neg_ne_zero.mpr hz.2, hz.1⟩

/-- 2. Off both axes, the knock turns the signs of the two parts a quarter. -/
theorem off_both_axes_the_knock_turns_the_signs_a_quarter (z : ℤ × ℤ) (hz : z.1 ≠ 0 ∧ z.2 ≠ 0) :
    decide (0 < -z.2) = !decide (0 < z.2) ∧ decide (0 < z.1) = decide (0 < z.1) := by
  refine ⟨?_, rfl⟩
  rcases lt_or_gt_of_ne hz.2 with h | h
  · have h1 : 0 < -z.2 := by omega
    have h2 : ¬ 0 < z.2 := by omega
    rw [decide_eq_true h1, decide_eq_false h2]
    rfl
  · have h1 : ¬ 0 < -z.2 := by omega
    rw [decide_eq_false h1, decide_eq_true h]
    rfl

/-- 3. Two marks reading the signs of the two parts of held numbers knocked one to the next, off both axes, read the
held states in quarter turns, and the first changes at every second knock. -/
theorem marks_reading_the_signs_of_the_two_parts_give_B_Q_and_the_halving_mark {n : ℕ}
    (h : Fin 4 → Fin n → Bool) (p q : Fin n) (z : Fin 4 → ℤ × ℤ)
    (hknock : ∀ c : Fin 4, z (c + 1) = (-(z c).2, (z c).1)) (hoff : (z 0).1 ≠ 0 ∧ (z 0).2 ≠ 0)
    (hp : ∀ c, h c p = decide (0 < (z c).1)) (hq : ∀ c, h c q = decide (0 < (z c).2)) :
    ReadByTwo h p q ∧ QuarterTurns h p q ∧ (h 2 p ≠ h 0 p ∧ h 3 p ≠ h 1 p) := by
  have off : ∀ c : Fin 4, (z c).1 ≠ 0 ∧ (z c).2 ≠ 0 := by
    have step1 : ∀ c : Fin 4, (z c).1 ≠ 0 ∧ (z c).2 ≠ 0 → (z (c + 1)).1 ≠ 0 ∧ (z (c + 1)).2 ≠ 0 := by
      intro c hc
      rw [hknock c]
      exact the_knock_keeps_a_number_off_both_axes (z c) hc
    have o1 := step1 0 hoff
    have o2 := step1 1 o1
    have o3 := step1 2 o2
    intro c
    match c with
    | ⟨0, _⟩ => exact hoff
    | ⟨1, _⟩ => exact o1
    | ⟨2, _⟩ => exact o2
    | ⟨3, _⟩ => exact o3
  have turn : ∀ c : Fin 4, h (c + 1) p = !(h c q) ∧ h (c + 1) q = h c p := by
    intro c
    rw [hp, hq, hp, hq, hknock c]
    exact ⟨(off_both_axes_the_knock_turns_the_signs_a_quarter (z c) (off c)).1, rfl⟩
  obtain ⟨hB, hQ⟩ :=
    (two_marks_read_in_quarter_turns_iff_the_knock_turns_their_pair_a_quarter h p q).2 (Or.inr turn)
  exact ⟨hB, hQ, read_in_quarter_turns_the_first_reading_mark_changes_at_every_second_knock h p q hB hQ⟩

/-- 4. A unit taken times 1 + i lies off both axes. -/
theorem a_unit_times_one_plus_i_lies_off_both_axes (z : ℤ × ℤ)
    (hz : z = (1, 1) ∨ z = (-1, 1) ∨ z = (-1, -1) ∨ z = (1, -1)) : z.1 ≠ 0 ∧ z.2 ≠ 0 := by
  rcases hz with rfl | rfl | rfl | rfl <;> decide

/-- 3 and 4: started at a unit times 1 + i. -/
theorem started_at_a_unit_times_one_plus_i_two_sign_reading_marks_give_B_Q_and_the_halving_mark {n : ℕ}
    (h : Fin 4 → Fin n → Bool) (p q : Fin n) (z : Fin 4 → ℤ × ℤ)
    (hknock : ∀ c : Fin 4, z (c + 1) = (-(z c).2, (z c).1))
    (h0 : z 0 = (1, 1) ∨ z 0 = (-1, 1) ∨ z 0 = (-1, -1) ∨ z 0 = (1, -1))
    (hp : ∀ c, h c p = decide (0 < (z c).1)) (hq : ∀ c, h c q = decide (0 < (z c).2)) :
    ReadByTwo h p q ∧ QuarterTurns h p q ∧ (h 2 p ≠ h 0 p ∧ h 3 p ≠ h 1 p) :=
  marks_reading_the_signs_of_the_two_parts_give_B_Q_and_the_halving_mark h p q z hknock
    (a_unit_times_one_plus_i_lies_off_both_axes (z 0) h0) hp hq

end APFOne.TheRingsConditions
