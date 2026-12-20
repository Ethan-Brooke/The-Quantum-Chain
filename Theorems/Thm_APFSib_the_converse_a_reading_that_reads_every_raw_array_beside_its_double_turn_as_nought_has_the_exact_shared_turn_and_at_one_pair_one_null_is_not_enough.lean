/-
APF Foundation Ledger — private research, Sib
name: APFSib_the_converse_a_reading_that_reads_every_raw_array_beside_its_double_turn_as_nought_has_the_exact_shared_turn_and_at_one_pair_one_null_is_not_enough
title: The converse: a reading that reads every raw array beside its double turn as nought has the exact shared turn, and at one pair one null is not enough
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (20 Dec 14:08): "Proceed", on Sib's two open items: M31, the converse stated by hand in
 Sib 628 section 3, and M30, Auditor 231 ("One comparison used twice": S(z,w) = B(z,w) + B(iz,iw), and S(iz,w) =
 B(iz,w) - B(z,iw); one null can separate the two sheets and let another pairing through). This seat's raw-joint
 packet (Closet 35e35de).
status: theorems on supplied definitions (those of Closet 35e35de).
statement:
 1. A raw pair with its first member negated is the raw pair negated.
 2. The double turn of the first-turned pair is minus the second-turned pair.
 3. One comparison used twice: the reading of the first-turned pair beside its double turn is the reading of the
    first-turned pair less the reading of the second-turned pair. So at a pair, the shared turn holds exactly when
    the first-turned pair beside its double turn reads nought.
 4. Every raw array on the conjugate sheet is half of itself beside its double turn.
 5. The converse: an additive reading that reads every raw array beside its double turn as nought reads the whole
    conjugate sheet as nought, and so has the exact shared turn.
 6. So an additive reading has the exact shared turn exactly when it reads every raw array beside its double turn
    as nought.
 7. The same with the sheets exchanged: the first-turned pair plus the second-turned pair lies on the product sheet;
    every raw array on the product sheet is half of itself less its double turn; and an additive reading has the
    opposite turn exactly when it reads every raw array less its double turn as nought.
 8. At one pair, one null is not enough: the reading of the (real part, imaginary part) entry reads the raw pair of
    1 + i and 1 + i beside its double turn as nought, yet tells the first-turned pair from the second-turned pair.
note: Statement 6 closes the converse Sib 628 stated by hand. Statements 3 and 8 are Auditor 231's comparison and
 table entry for Re(z) Im(w), read on raw arrays: a null at the pair alone does not give the shared turn, the same
 comparison at the first member turned does, and the universal form (statement 6) needs only the one family of
 comparisons because it ranges over every array. Nothing here derives P10: whether a required downstream operation
 reads every raw array beside its double turn as nought is the open question. No count change is claimed. No lane.
 No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Definitions.Def_APFSib_TheRawArrayOfTwoGaussianMembersItsDoubleTurnAndItsProductAndConjugateReadings
import Theorems.Thm_APFSib_the_raw_joint_is_both_sheets_an_additive_reading_with_the_exact_shared_turn_reads_a_raw_array_beside_its_double_turn_as_nought_and_no_faithful_one_can

set_option autoImplicit false

namespace APFSib.RawSheets

open Complex

/-- 1. A raw pair with its first member negated is the raw pair negated. -/
theorem a_raw_pair_with_its_first_member_negated_is_the_raw_pair_negated (z w : ℂ) :
    raw (-z) w = -raw z w := by
  funext j l; fin_cases j <;> fin_cases l <;> simp [raw]

/-- 2. The double turn of the first-turned pair is minus the second-turned pair. -/
theorem the_double_turn_of_the_first_turned_pair_is_minus_the_second_turned_pair (z w : ℂ) :
    dbl (raw (I * z) w) = -raw z (I * w) := by
  rw [the_double_turn_of_a_raw_pair_is_the_raw_pair_of_both_turned, ← mul_assoc, I_mul_I, neg_one_mul,
    a_raw_pair_with_its_first_member_negated_is_the_raw_pair_negated]

/-- 3. One comparison used twice: the first-turned pair beside its double turn reads as the first-turned pair less
the second-turned pair. -/
theorem one_comparison_used_twice {M : Type*} [AddCommGroup M] (L : Raw →+ M) (z w : ℂ) :
    L (raw (I * z) w + dbl (raw (I * z) w)) = L (raw (I * z) w) - L (raw z (I * w)) := by
  rw [the_double_turn_of_the_first_turned_pair_is_minus_the_second_turned_pair, map_add, map_neg, sub_eq_add_neg]

/-- 3. So at a pair, the shared turn holds exactly when the first-turned pair beside its double turn reads nought. -/
theorem at_a_pair_the_shared_turn_is_the_first_turned_pair_beside_its_double_turn_read_as_nought {M : Type*}
    [AddCommGroup M] (L : Raw →+ M) (z w : ℂ) :
    L (raw (I * z) w) = L (raw z (I * w)) ↔ L (raw (I * z) w + dbl (raw (I * z) w)) = 0 := by
  rw [one_comparison_used_twice, sub_eq_zero]

/-- 4. Every raw array on the conjugate sheet is half of itself beside its double turn. -/
theorem a_conjugate_sheet_array_is_half_of_itself_beside_its_double_turn (A : Raw) (h : prodRead A = 0) :
    A = (fun j l => A j l / 2) + dbl (fun j l => A j l / 2) := by
  have r := congrArg Complex.re h
  have i := congrArg Complex.im h
  simp only [prodRead, Complex.zero_re, Complex.zero_im] at r i
  funext j l
  fin_cases j <;> fin_cases l <;> simp [dbl] <;> linarith

/-- 5. The converse: a reading that reads every raw array beside its double turn as nought reads the conjugate
sheet as nought. -/
theorem a_reading_that_reads_every_raw_array_beside_its_double_turn_as_nought_reads_the_conjugate_sheet_as_nought
    {M : Type*} [AddCommGroup M] (L : Raw →+ M) (hL : ∀ A : Raw, L (A + dbl A) = 0) (A : Raw)
    (h : prodRead A = 0) : L A = 0 := by
  rw [a_conjugate_sheet_array_is_half_of_itself_beside_its_double_turn A h]
  exact hL _

/-- 5. So it has the exact shared turn. -/
theorem so_it_has_the_exact_shared_turn {M : Type*} [AddCommGroup M] (L : Raw →+ M)
    (hL : ∀ A : Raw, L (A + dbl A) = 0) (z w : ℂ) : L (raw (I * z) w) = L (raw z (I * w)) := by
  have := a_reading_that_reads_every_raw_array_beside_its_double_turn_as_nought_reads_the_conjugate_sheet_as_nought
    L hL _ (first_turned_less_second_turned_lies_on_the_conjugate_sheet z w).1
  rwa [map_sub, sub_eq_zero] at this

/-- 6. An additive reading has the exact shared turn exactly when it reads every raw array beside its double turn
as nought. -/
theorem an_additive_reading_has_the_exact_shared_turn_iff_it_reads_every_raw_array_beside_its_double_turn_as_nought
    {M : Type*} [AddCommGroup M] (L : Raw →+ M) :
    (∀ z w : ℂ, L (raw (I * z) w) = L (raw z (I * w))) ↔ ∀ A : Raw, L (A + dbl A) = 0 :=
  ⟨fun hL A => so_it_reads_every_raw_array_beside_its_double_turn_as_nought L hL A,
    fun hL z w => so_it_has_the_exact_shared_turn L hL z w⟩

/-- 7. The first-turned pair plus the second-turned pair lies on the product sheet. -/
theorem first_turned_plus_second_turned_lies_on_the_product_sheet (z w : ℂ) :
    conjRead (raw (I * z) w + raw z (I * w)) = 0 := by
  rw [the_conjugate_reading_adds, the_conjugate_reading_of_a_raw_pair_is_the_conjugate_product,
    the_conjugate_reading_of_a_raw_pair_is_the_conjugate_product, map_mul, Complex.conj_I]
  ring

/-- 7. Every raw array on the product sheet is half of itself less its double turn. -/
theorem a_product_sheet_array_is_half_of_itself_less_its_double_turn (A : Raw) (h : conjRead A = 0) :
    A = (fun j l => A j l / 2) - dbl (fun j l => A j l / 2) := by
  have r := congrArg Complex.re h
  have i := congrArg Complex.im h
  simp only [conjRead, Complex.zero_re, Complex.zero_im] at r i
  funext j l
  fin_cases j <;> fin_cases l <;> simp [dbl] <;> linarith

/-- 7. A reading that reads every raw array less its double turn as nought has the opposite turn. -/
theorem a_reading_that_reads_every_raw_array_less_its_double_turn_as_nought_has_the_opposite_turn {M : Type*}
    [AddCommGroup M] (L : Raw →+ M) (hL : ∀ A : Raw, L (A - dbl A) = 0) (z w : ℂ) :
    L (raw (I * z) w) = -L (raw z (I * w)) := by
  have h0 : L (raw (I * z) w + raw z (I * w)) = 0 := by
    rw [a_product_sheet_array_is_half_of_itself_less_its_double_turn _
      (first_turned_plus_second_turned_lies_on_the_product_sheet z w)]
    exact hL _
  rw [map_add] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- 7. An additive reading has the opposite turn exactly when it reads every raw array less its double turn as
nought. -/
theorem an_additive_reading_has_the_opposite_turn_iff_it_reads_every_raw_array_less_its_double_turn_as_nought
    {M : Type*} [AddCommGroup M] (L : Raw →+ M) :
    (∀ z w : ℂ, L (raw (I * z) w) = -L (raw z (I * w))) ↔ ∀ A : Raw, L (A - dbl A) = 0 :=
  ⟨fun hL A => so_it_reads_every_raw_array_less_its_double_turn_as_nought L hL A,
    fun hL z w => a_reading_that_reads_every_raw_array_less_its_double_turn_as_nought_has_the_opposite_turn L hL z w⟩

/-- 8. At one pair, one null is not enough: the (real part, imaginary part) entry reads the raw pair of 1 + i and
1 + i beside its double turn as nought, yet tells the first-turned pair from the second-turned pair. -/
theorem at_one_pair_one_null_is_not_enough :
    ∃ L : Raw →+ ℝ, L (raw (1 + I) (1 + I) + dbl (raw (1 + I) (1 + I))) = 0 ∧
      L (raw (I * (1 + I)) (1 + I)) ≠ L (raw (1 + I) (I * (1 + I))) := by
  refine ⟨⟨⟨fun A => A 0 1, rfl⟩, fun _ _ => rfl⟩, ?_, ?_⟩
  · simp [raw, dbl]
  · simp [raw]
    norm_num

end APFSib.RawSheets
