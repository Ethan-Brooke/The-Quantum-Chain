/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-17; not gated, not reviewed)
name: APFSib_at_the_K4_end_one_quarter_turn_up_to_sense_leaves_two_readings_the_fold_or_the_fold_with_one_table_read_the_other_way_round
title: At the K4 end, one quarter turn up to sense leaves two readings: the fold, or the fold with one table read the
 other way round
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-17 05:37 Pacific: "Keep pushing - we can derive this". The basement as installed:
 "The raw form of the occupant has one orientation, the same in every occupant: it reads its two outputs the same way
 round." The author installing it, 13 December 15:54: "we can have a short sentence on the fixed orientation of the raw
 form of the occupant added to its def - derive the rest". Its terms on file (the drafting session's words): "every
 reading of the occupant, every table of it, reads them in that order". Built on row 556.
status: theorems on supplied definitions (row 556). Here "one orientation" is read as: on the raw form, the two ways'
 knocks, each a quarter turn of the whole, are one quarter turn up to sense. No hypothesis says how either knock acts.
 Research under record 196; no count change.
statement: in words. For an additive whole-number reading of one block of the raw joint:
 1. it cannot tell the two knocks apart exactly when it reads the block only through the fold's two parts;
 2. it cannot tell the first knock from the second knock's reverse exactly when it reads the block only through the
    two parts of the fold with the second table read the other way round;
 3. so a reading on which the two knocks are one quarter turn up to sense reads only one of those two folds.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_the_raw_joint_of_two_ways_folds_onto_the_paper_6_joint_the_raw_pair_to_the_pair_both_knocks_to_its_quarter_turn_the_factor_of_two_kept_and_sibs_steps_on_it

set_option autoImplicit false

namespace APFSib.OneTurnUpToSense

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants APFOccupant.RankFour

/-- 1. A reading cannot tell the two knocks apart exactly when it reads only the fold's two parts. -/
theorem a_reading_cannot_tell_the_two_knocks_apart_exactly_when_it_reads_only_the_folds_two_parts
    (R : Joint → ℤ) (v0 v1 v2 v3 : ℤ) (hR : ∀ x : Joint, R x = x.a * v0 + x.b * v1 + x.c * v2 + x.d * v3) :
    (∀ x, R (knockA x) = R (knockB x)) ↔ ∃ p q : ℤ, ∀ x, R x = p * (fold x).re + q * (fold x).im := by
  constructor
  · intro h
    have e1 := h ⟨1, 0, 0, 0⟩
    have e2 := h ⟨0, 1, 0, 0⟩
    simp only [hR, knockA, knockB] at e1 e2
    refine ⟨v0, v1, fun x => ?_⟩
    rw [hR]
    simp only [fold]
    have h3 : v3 = -v0 := by linarith
    have h2 : v2 = v1 := by linarith
    rw [h3, h2]
    ring
  · rintro ⟨p, q, hpq⟩ x
    rw [hpq, hpq]
    simp only [fold, knockA, knockB]
    ring

/-- 2. A reading cannot tell the first knock from the second knock's reverse exactly when it reads only the fold with
the second table read the other way round. -/
theorem a_reading_cannot_tell_the_first_knock_from_the_second_reversed_exactly_when_it_reads_only_the_exchanged_fold
    (R : Joint → ℤ) (v0 v1 v2 v3 : ℤ) (hR : ∀ x : Joint, R x = x.a * v0 + x.b * v1 + x.c * v2 + x.d * v3) :
    (∀ x, R (knockA x) = R (neg (knockB x))) ↔
      ∃ p q : ℤ, ∀ x, R x = p * (fold ⟨x.c, x.d, x.a, x.b⟩).re + q * (fold ⟨x.c, x.d, x.a, x.b⟩).im := by
  constructor
  · intro h
    have e1 := h ⟨1, 0, 0, 0⟩
    have e2 := h ⟨0, 1, 0, 0⟩
    simp only [hR, knockA, knockB, neg] at e1 e2
    refine ⟨-v1, v0, fun x => ?_⟩
    rw [hR]
    simp only [fold]
    have h3 : v3 = v0 := by linarith
    have h2 : v2 = -v1 := by linarith
    rw [h3, h2]
    ring
  · rintro ⟨p, q, hpq⟩ x
    rw [hpq, hpq]
    simp only [fold, knockA, knockB, neg]
    ring

/-- 3. So a reading on which the two knocks are one quarter turn up to sense reads only one of the two folds. -/
theorem one_quarter_turn_up_to_sense_leaves_the_fold_or_the_fold_with_one_table_read_the_other_way_round
    (R : Joint → ℤ) (v0 v1 v2 v3 : ℤ) (hR : ∀ x : Joint, R x = x.a * v0 + x.b * v1 + x.c * v2 + x.d * v3)
    (one : (∀ x, R (knockA x) = R (knockB x)) ∨ (∀ x, R (knockA x) = R (neg (knockB x)))) :
    (∃ p q : ℤ, ∀ x, R x = p * (fold x).re + q * (fold x).im) ∨
      (∃ p q : ℤ, ∀ x, R x = p * (fold ⟨x.c, x.d, x.a, x.b⟩).re + q * (fold ⟨x.c, x.d, x.a, x.b⟩).im) := by
  rcases one with h | h
  · exact Or.inl ((a_reading_cannot_tell_the_two_knocks_apart_exactly_when_it_reads_only_the_folds_two_parts
      R v0 v1 v2 v3 hR).1 h)
  · exact Or.inr
      ((a_reading_cannot_tell_the_first_knock_from_the_second_reversed_exactly_when_it_reads_only_the_exchanged_fold
        R v0 v1 v2 v3 hR).1 h)

end APFSib.OneTurnUpToSense
