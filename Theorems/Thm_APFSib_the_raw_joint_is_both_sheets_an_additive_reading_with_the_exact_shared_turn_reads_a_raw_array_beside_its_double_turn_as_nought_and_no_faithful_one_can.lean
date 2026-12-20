/-
APF Foundation Ledger — private research, Sib
name: APFSib_the_raw_joint_is_both_sheets_an_additive_reading_with_the_exact_shared_turn_reads_a_raw_array_beside_its_double_turn_as_nought_and_no_faithful_one_can
title: The raw joint is both sheets: an additive reading with the exact shared turn reads a raw array beside its double turn as nought, and no faithful one can
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (20 Dec 13:34): "Check msgs then push ahead". Seeker 317 (Closet 1aaf02d). Record 235. Sib
 612's R2. This seat's like-members packet (Closet 9a83bdb).
status: theorems on supplied definitions.
statement:
 1. The product reading of a raw pair is z w, and the conjugate reading is z conj(w). The double turn of a raw pair is
    the raw pair of both members turned.
 2. The double turn is minus one on the product reading and one on the conjugate reading. The two readings together
    fix the raw array.
 3. A raw array beside its double turn lies on the conjugate sheet (product reading nought, conjugate reading
    doubled), and less its double turn on the product sheet. On Seeker 317's all-ones array neither is nought.
 4. Turning the first member less turning the second lies on the conjugate sheet, reading 2i z conj(w) there; and
    every raw array on the conjugate sheet is one such difference.
 5. So an additive reading of raw arrays that cannot tell the first member turned from the second turned, exactly
    and not up to a turn, reads every raw array on the conjugate sheet as nought; it reads every raw array beside its
    double turn as nought; it reads alike any two raw arrays with one product reading; and the product reading is
    such a reading. No faithful additive reading is such a reading.
 6. The same with the sheets exchanged: a reading for which turning the first member is minus turning the second
    reads the product sheet as nought, and every raw array less its double turn as nought.
note: This answers Seeker 317's next test for P10, "an already required downstream operation whose complete physical
 answers identify one of these live arrays with zero". On the raw joint, which carries both sheets, the downstream
 operation that makes A + T(A) invisible is any additive reading that cannot tell the first member turned from the
 second turned, exactly; the product reading is the most faithful such. That is P10's shared turn, read at the raw
 joint, and it is Sib 612's R2 in its exact additive form. R2 read on states, up to a turn of the whole joint, holds on
 both sheets (Closet 9a83bdb, statement 9), which is why it could not choose; read exactly and additively it chooses
 the product sheet. No derivation of P10 is claimed: whether a required downstream operation cannot tell the two
 turns apart exactly is the physical question, now sharpened. No count change is claimed. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Definitions.Def_APFSib_TheRawArrayOfTwoGaussianMembersItsDoubleTurnAndItsProductAndConjugateReadings

set_option autoImplicit false

namespace APFSib.RawSheets

open Complex

/-- 1. The product reading of a raw pair is the product. -/
theorem the_product_reading_of_a_raw_pair_is_the_product (z w : ℂ) : prodRead (raw z w) = z * w := by
  apply Complex.ext <;> simp only [prodRead, raw, Complex.mul_re, Complex.mul_im, Matrix.cons_val_zero,
    Matrix.cons_val_one]

/-- 1. The conjugate reading of a raw pair is the conjugate product. -/
theorem the_conjugate_reading_of_a_raw_pair_is_the_conjugate_product (z w : ℂ) :
    conjRead (raw z w) = z * (starRingEnd ℂ) w := by
  apply Complex.ext <;> simp only [conjRead, raw, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- 1. The double turn of a raw pair is the raw pair of both members turned. -/
theorem the_double_turn_of_a_raw_pair_is_the_raw_pair_of_both_turned (z w : ℂ) :
    dbl (raw z w) = raw (I * z) (I * w) := by
  funext j l; fin_cases j <;> fin_cases l <;> simp [dbl, raw]

theorem the_product_reading_adds (A B : Raw) : prodRead (A + B) = prodRead A + prodRead B := by
  apply Complex.ext <;> simp only [prodRead, Pi.add_apply, Complex.add_re, Complex.add_im] <;> ring

theorem the_product_reading_subtracts (A B : Raw) : prodRead (A - B) = prodRead A - prodRead B := by
  apply Complex.ext <;> simp only [prodRead, Pi.sub_apply, Complex.sub_re, Complex.sub_im] <;> ring

theorem the_conjugate_reading_adds (A B : Raw) : conjRead (A + B) = conjRead A + conjRead B := by
  apply Complex.ext <;> simp only [conjRead, Pi.add_apply, Complex.add_re, Complex.add_im] <;> ring

theorem the_conjugate_reading_subtracts (A B : Raw) : conjRead (A - B) = conjRead A - conjRead B := by
  apply Complex.ext <;> simp only [conjRead, Pi.sub_apply, Complex.sub_re, Complex.sub_im] <;> ring

/-- 2. The double turn is minus one on the product reading. -/
theorem the_double_turn_reverses_the_product_reading (A : Raw) : prodRead (dbl A) = -prodRead A := by
  apply Complex.ext <;> simp only [prodRead, dbl, Complex.neg_re, Complex.neg_im, Matrix.cons_val_zero,
    Matrix.cons_val_one] <;> ring

/-- 2. The double turn is one on the conjugate reading. -/
theorem the_double_turn_keeps_the_conjugate_reading (A : Raw) : conjRead (dbl A) = conjRead A := by
  apply Complex.ext <;> simp only [conjRead, dbl, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- 2. The two readings together fix the raw array. -/
theorem the_two_readings_together_fix_the_raw_array (A B : Raw) (h1 : prodRead A = prodRead B)
    (h2 : conjRead A = conjRead B) : A = B := by
  have r1 := congrArg Complex.re h1
  have i1 := congrArg Complex.im h1
  have r2 := congrArg Complex.re h2
  have i2 := congrArg Complex.im h2
  simp only [prodRead, conjRead] at r1 i1 r2 i2
  funext j l
  fin_cases j <;> fin_cases l <;> simp <;> linarith

/-- 3. A raw array beside its double turn lies on the conjugate sheet. -/
theorem a_raw_array_beside_its_double_turn_lies_on_the_conjugate_sheet (A : Raw) :
    prodRead (A + dbl A) = 0 ∧ conjRead (A + dbl A) = 2 * conjRead A := by
  rw [the_product_reading_adds, the_conjugate_reading_adds, the_double_turn_reverses_the_product_reading,
    the_double_turn_keeps_the_conjugate_reading]
  constructor <;> ring

/-- 3. A raw array less its double turn lies on the product sheet. -/
theorem a_raw_array_less_its_double_turn_lies_on_the_product_sheet (A : Raw) :
    conjRead (A - dbl A) = 0 ∧ prodRead (A - dbl A) = 2 * prodRead A := by
  rw [the_product_reading_subtracts, the_conjugate_reading_subtracts, the_double_turn_reverses_the_product_reading,
    the_double_turn_keeps_the_conjugate_reading]
  constructor <;> ring

/-- 3. On Seeker 317's all-ones array, neither the sum nor the difference is nought. -/
theorem on_the_all_ones_array_both_the_sum_and_the_difference_are_live :
    (fun _ _ => (1 : ℝ)) + dbl (fun _ _ => (1 : ℝ)) ≠ 0 ∧ (fun _ _ => (1 : ℝ)) - dbl (fun _ _ => (1 : ℝ)) ≠ 0 := by
  constructor
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [dbl] at this
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [dbl] at this

/-- 4. Turning the first member less turning the second lies on the conjugate sheet. -/
theorem first_turned_less_second_turned_lies_on_the_conjugate_sheet (z w : ℂ) :
    prodRead (raw (I * z) w - raw z (I * w)) = 0 ∧
      conjRead (raw (I * z) w - raw z (I * w)) = 2 * I * z * (starRingEnd ℂ) w := by
  rw [the_product_reading_subtracts, the_conjugate_reading_subtracts, the_product_reading_of_a_raw_pair_is_the_product,
    the_product_reading_of_a_raw_pair_is_the_product, the_conjugate_reading_of_a_raw_pair_is_the_conjugate_product,
    the_conjugate_reading_of_a_raw_pair_is_the_conjugate_product, map_mul, Complex.conj_I]
  constructor <;> ring

/-- 4. Every raw array on the conjugate sheet is one such difference. -/
theorem every_raw_array_on_the_conjugate_sheet_is_first_turned_less_second_turned (A : Raw) (h : prodRead A = 0) :
    A = raw (I * 1) ⟨A 1 0, A 0 0⟩ - raw 1 (I * ⟨A 1 0, A 0 0⟩) := by
  have r := congrArg Complex.re h
  have i := congrArg Complex.im h
  simp only [prodRead, Complex.zero_re, Complex.zero_im] at r i
  funext j l
  fin_cases j <;> fin_cases l <;> simp [raw] <;> linarith

/-- 4. Every raw array on the product sheet is a first turned plus second turned. -/
theorem every_raw_array_on_the_product_sheet_is_first_turned_plus_second_turned (A : Raw) (h : conjRead A = 0) :
    A = raw (I * 1) ⟨A 1 0, A 1 1⟩ + raw 1 (I * ⟨A 1 0, A 1 1⟩) := by
  have r := congrArg Complex.re h
  have i := congrArg Complex.im h
  simp only [conjRead, Complex.zero_re, Complex.zero_im] at r i
  funext j l
  fin_cases j <;> fin_cases l <;> simp [raw] <;> linarith

/-- 5. An additive reading that cannot tell the first turned from the second turned, exactly, reads the conjugate
sheet as nought. -/
theorem an_additive_reading_with_the_exact_shared_turn_reads_the_conjugate_sheet_as_nought {M : Type*}
    [AddCommGroup M] (L : Raw →+ M) (hL : ∀ z w : ℂ, L (raw (I * z) w) = L (raw z (I * w))) (A : Raw)
    (h : prodRead A = 0) : L A = 0 := by
  rw [every_raw_array_on_the_conjugate_sheet_is_first_turned_less_second_turned A h, map_sub, hL, sub_self]

/-- 5. So it reads every raw array beside its double turn as nought. -/
theorem so_it_reads_every_raw_array_beside_its_double_turn_as_nought {M : Type*} [AddCommGroup M]
    (L : Raw →+ M) (hL : ∀ z w : ℂ, L (raw (I * z) w) = L (raw z (I * w))) (A : Raw) : L (A + dbl A) = 0 :=
  an_additive_reading_with_the_exact_shared_turn_reads_the_conjugate_sheet_as_nought L hL _
    (a_raw_array_beside_its_double_turn_lies_on_the_conjugate_sheet A).1

/-- 5. And it reads alike any two raw arrays with one product reading. -/
theorem and_it_reads_alike_any_two_raw_arrays_with_one_product_reading {M : Type*} [AddCommGroup M]
    (L : Raw →+ M) (hL : ∀ z w : ℂ, L (raw (I * z) w) = L (raw z (I * w))) (A B : Raw)
    (h : prodRead A = prodRead B) : L A = L B := by
  have e : prodRead (A - B) = 0 := by rw [the_product_reading_subtracts, h, sub_self]
  have := an_additive_reading_with_the_exact_shared_turn_reads_the_conjugate_sheet_as_nought L hL (A - B) e
  rw [map_sub, sub_eq_zero] at this
  exact this

/-- 5. The product reading cannot tell the first turned from the second turned. -/
theorem the_product_reading_cannot_tell_the_first_turned_from_the_second (z w : ℂ) :
    prodRead (raw (I * z) w) = prodRead (raw z (I * w)) := by
  rw [the_product_reading_of_a_raw_pair_is_the_product, the_product_reading_of_a_raw_pair_is_the_product]; ring

/-- 5. No faithful additive reading has the exact shared turn. -/
theorem no_faithful_additive_reading_has_the_exact_shared_turn {M : Type*} [AddCommGroup M] (L : Raw →+ M)
    (hL : ∀ z w : ℂ, L (raw (I * z) w) = L (raw z (I * w))) : ¬ Function.Injective L := by
  intro hinj
  have h0 := so_it_reads_every_raw_array_beside_its_double_turn_as_nought L hL (fun _ _ => (1 : ℝ))
  rw [← map_zero L] at h0
  exact on_the_all_ones_array_both_the_sum_and_the_difference_are_live.1 (hinj h0)

/-- 6. A reading for which turning the first member is minus turning the second reads the product sheet as nought. -/
theorem a_reading_with_the_opposite_turn_reads_the_product_sheet_as_nought {M : Type*} [AddCommGroup M]
    (L : Raw →+ M) (hL : ∀ z w : ℂ, L (raw (I * z) w) = -L (raw z (I * w))) (A : Raw) (h : conjRead A = 0) :
    L A = 0 := by
  rw [every_raw_array_on_the_product_sheet_is_first_turned_plus_second_turned A h, map_add, hL, neg_add_cancel]

/-- 6. So it reads every raw array less its double turn as nought. -/
theorem so_it_reads_every_raw_array_less_its_double_turn_as_nought {M : Type*} [AddCommGroup M]
    (L : Raw →+ M) (hL : ∀ z w : ℂ, L (raw (I * z) w) = -L (raw z (I * w))) (A : Raw) : L (A - dbl A) = 0 :=
  a_reading_with_the_opposite_turn_reads_the_product_sheet_as_nought L hL _
    (a_raw_array_less_its_double_turn_lies_on_the_product_sheet A).1

end APFSib.RawSheets
