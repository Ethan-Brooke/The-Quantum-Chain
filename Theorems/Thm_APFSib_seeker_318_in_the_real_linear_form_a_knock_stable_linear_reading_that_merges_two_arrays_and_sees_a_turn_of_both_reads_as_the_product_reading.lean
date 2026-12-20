/-
APF Foundation Ledger — private research, Sib
name: APFSib_seeker_318_in_the_real_linear_form_a_knock_stable_linear_reading_that_merges_two_arrays_and_sees_a_turn_of_both_reads_as_the_product_reading
title: Seeker 318 in the real linear form: a knock-stable linear reading that merges two arrays and sees a turn of both reads as the product reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (20 Dec 14:27), item M34 on the To-do Sheet. Seeker 318 (Closet beafa7e, Loss318 and
 Close318): on integer arrays, a reading stable under the two individual knocks, additive with torsion-free output,
 that merges two arrays anywhere and detects a turn of both somewhere has exactly the product kernel. Sib 631:
 over the reals additivity alone is not enough, so the real form is stated for R-linear readings. This seat's
 raw-joint packet (Closet 35e35de).
status: theorems on supplied definitions.
statement:
 1. The two knocks act on raw pairs as the knocks of the members: knocking the first member of the raw pair of z
    and w gives the raw pair of i z and w, and knocking the second gives the raw pair of z and i w. The double turn
    is the first knock after the second.
 2. Each knock turns the product reading by i. The first knock turns the conjugate reading by i, the second by -i.
 3. On the conjugate sheet, a nonzero array and its first knock span the sheet over the reals; the same on the
    product sheet.
 4. So a linear reading whose kernel is stable under the two knocks, and which reads a nonzero array of one sheet
    as nought, reads the whole of that sheet as nought.
 5. If such a reading sees a turn of both somewhere (some array and its double turn read apart), it reads no
    nonzero array of the product sheet as nought.
 6. The criterion: a linear reading whose kernel is stable under the two knocks, which merges some two arrays and
    sees a turn of both somewhere, reads two arrays alike exactly when their product readings agree.
 7. The product reading is stable under the two knocks, merges two arrays and sees a turn of both. The conjugate
    reading is stable and merges two arrays, but sees no turn of both.
note: Statement 6 is Seeker 318's Loss318 in the real form, for R-linear readings into any real vector space, on
 the raw arrays of 35e35de. It needs no assumption that the reading cannot tell the first member turned from the
 second: a stable kernel that holds anything at all, with a turn of both still seen, is exactly the conjugate
 sheet. Over the reals, additivity alone would not do (Sib 631, by hand: a Q-linear map can keep part of the
 conjugate sheet with a stable kernel). Seeing a turn of both is an amplitude-level condition: for outcome weights
 alone a turn of both members is a global sign. Nothing here derives P10: whether a required receiver loses
 anything of the raw joint and still sees a turn of both is the open question (S11). No count change is claimed.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Basic
import Definitions.Def_APFSib_TheRawArrayOfTwoGaussianMembersItsDoubleTurnAndItsProductAndConjugateReadings
import Definitions.Def_APFSib_TheTwoSingleKnocksOnRawArrays
import Theorems.Thm_APFSib_the_raw_joint_is_both_sheets_an_additive_reading_with_the_exact_shared_turn_reads_a_raw_array_beside_its_double_turn_as_nought_and_no_faithful_one_can

set_option autoImplicit false

namespace APFSib.RawSheets

open Complex

/-- A raw array is fixed by its four entries. -/
theorem a_raw_array_is_fixed_by_its_four_entries (A B : Raw) (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  funext j l
  fin_cases j <;> fin_cases l
  exacts [h00, h01, h10, h11]

/-- 1. Knocking the first member of a raw pair. -/
theorem knocking_the_first_member_of_a_raw_pair (z w : ℂ) : knockFirst (raw z w) = raw (I * z) w := by
  funext j l; fin_cases j <;> fin_cases l <;> simp [knockFirst, raw]

/-- 1. Knocking the second member of a raw pair. -/
theorem knocking_the_second_member_of_a_raw_pair (z w : ℂ) : knockSecond (raw z w) = raw z (I * w) := by
  funext j l; fin_cases j <;> fin_cases l <;> simp [knockSecond, raw]

/-- 1. The double turn is the first knock after the second. -/
theorem the_double_turn_is_the_first_knock_after_the_second (A : Raw) : dbl A = knockFirst (knockSecond A) := by
  funext j l; fin_cases j <;> fin_cases l <;> simp [dbl, knockFirst, knockSecond]

/-- 2. The first knock turns the product reading by i. -/
theorem the_first_knock_turns_the_product_reading (A : Raw) : prodRead (knockFirst A) = I * prodRead A := by
  apply Complex.ext <;> simp [prodRead, knockFirst] <;> ring

/-- 2. The second knock turns the product reading by i. -/
theorem the_second_knock_turns_the_product_reading (A : Raw) : prodRead (knockSecond A) = I * prodRead A := by
  apply Complex.ext <;> simp [prodRead, knockSecond] <;> ring

/-- 2. The first knock turns the conjugate reading by i. -/
theorem the_first_knock_turns_the_conjugate_reading (A : Raw) : conjRead (knockFirst A) = I * conjRead A := by
  apply Complex.ext <;> simp [conjRead, knockFirst]
  ring

/-- 2. The second knock turns the conjugate reading by minus i. -/
theorem the_second_knock_turns_the_conjugate_reading (A : Raw) :
    conjRead (knockSecond A) = -I * conjRead A := by
  apply Complex.ext <;> simp [conjRead, knockSecond] <;> ring

/-- 3. On the conjugate sheet, a nonzero array and its first knock span the sheet. -/
theorem a_nonzero_conjugate_sheet_array_and_its_first_knock_span_the_conjugate_sheet (c C : Raw)
    (hc : prodRead c = 0) (hc0 : c ≠ 0) (hC : prodRead C = 0) :
    ∃ α β : ℝ, C = α • c + β • knockFirst c := by
  have r := congrArg Complex.re hc
  have i := congrArg Complex.im hc
  have R := congrArg Complex.re hC
  have J := congrArg Complex.im hC
  simp only [prodRead, Complex.zero_re, Complex.zero_im] at r i R J
  have e11 : c 1 1 = c 0 0 := by linarith
  have e01 : c 0 1 = -c 1 0 := by linarith
  have E11 : C 1 1 = C 0 0 := by linarith
  have E01 : C 0 1 = -C 1 0 := by linarith
  have hn : c 0 0 ^ 2 + c 1 0 ^ 2 ≠ 0 := by
    intro h
    have h1 : c 0 0 = 0 := by nlinarith [sq_nonneg (c 0 0), sq_nonneg (c 1 0)]
    have h2 : c 1 0 = 0 := by nlinarith [sq_nonneg (c 0 0), sq_nonneg (c 1 0)]
    exact hc0 (a_raw_array_is_fixed_by_its_four_entries c 0 (by rw [h1]; rfl) (by rw [e01, h2]; simp)
      (by rw [h2]; rfl) (by rw [e11, h1]; rfl))
  refine ⟨(C 0 0 * c 0 0 + C 1 0 * c 1 0) / (c 0 0 ^ 2 + c 1 0 ^ 2),
    (C 1 0 * c 0 0 - C 0 0 * c 1 0) / (c 0 0 ^ 2 + c 1 0 ^ 2), ?_⟩
  apply a_raw_array_is_fixed_by_its_four_entries <;>
    simp only [knockFirst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  · field_simp; ring
  · rw [E01, e01, e11]; field_simp; ring
  · field_simp; ring
  · rw [E11, e11, e01]; field_simp; ring

/-- 3. On the product sheet, a nonzero array and its first knock span the sheet. -/
theorem a_nonzero_product_sheet_array_and_its_first_knock_span_the_product_sheet (p P : Raw)
    (hp : conjRead p = 0) (hp0 : p ≠ 0) (hP : conjRead P = 0) :
    ∃ α β : ℝ, P = α • p + β • knockFirst p := by
  have r := congrArg Complex.re hp
  have i := congrArg Complex.im hp
  have R := congrArg Complex.re hP
  have J := congrArg Complex.im hP
  simp only [conjRead, Complex.zero_re, Complex.zero_im] at r i R J
  have e11 : p 1 1 = -p 0 0 := by linarith
  have e01 : p 0 1 = p 1 0 := by linarith
  have E11 : P 1 1 = -P 0 0 := by linarith
  have E01 : P 0 1 = P 1 0 := by linarith
  have hn : p 0 0 ^ 2 + p 1 0 ^ 2 ≠ 0 := by
    intro h
    have h1 : p 0 0 = 0 := by nlinarith [sq_nonneg (p 0 0), sq_nonneg (p 1 0)]
    have h2 : p 1 0 = 0 := by nlinarith [sq_nonneg (p 0 0), sq_nonneg (p 1 0)]
    exact hp0 (a_raw_array_is_fixed_by_its_four_entries p 0 (by rw [h1]; rfl) (by rw [e01, h2]; rfl)
      (by rw [h2]; rfl) (by rw [e11, h1]; simp))
  refine ⟨(P 0 0 * p 0 0 + P 1 0 * p 1 0) / (p 0 0 ^ 2 + p 1 0 ^ 2),
    (P 1 0 * p 0 0 - P 0 0 * p 1 0) / (p 0 0 ^ 2 + p 1 0 ^ 2), ?_⟩
  apply a_raw_array_is_fixed_by_its_four_entries <;>
    simp only [knockFirst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  · field_simp; ring
  · rw [E01, e01, e11]; field_simp; ring
  · field_simp; ring
  · rw [E11, e11, e01]; field_simp; ring

/-- A kernel stable under the two knocks holds the double turn of what it holds. -/
theorem a_knock_stable_kernel_holds_the_double_turn {M : Type*} [AddCommGroup M] [Module ℝ M]
    (L : Raw →ₗ[ℝ] M) (hS : ∀ A : Raw, L A = 0 → L (knockFirst A) = 0 ∧ L (knockSecond A) = 0) (A : Raw)
    (h : L A = 0) : L (dbl A) = 0 := by
  rw [the_double_turn_is_the_first_knock_after_the_second]
  exact (hS _ (hS A h).2).1

/-- 4. A knock-stable linear reading that reads a nonzero conjugate-sheet array as nought reads the whole
conjugate sheet as nought. -/
theorem a_knock_stable_linear_reading_holding_a_nonzero_conjugate_array_holds_the_conjugate_sheet {M : Type*}
    [AddCommGroup M] [Module ℝ M] (L : Raw →ₗ[ℝ] M)
    (hS : ∀ A : Raw, L A = 0 → L (knockFirst A) = 0 ∧ L (knockSecond A) = 0) (c : Raw) (hc : prodRead c = 0)
    (hc0 : c ≠ 0) (hL : L c = 0) (C : Raw) (hC : prodRead C = 0) : L C = 0 := by
  obtain ⟨α, β, e⟩ := a_nonzero_conjugate_sheet_array_and_its_first_knock_span_the_conjugate_sheet c C hc hc0 hC
  rw [e, map_add, map_smul, map_smul, hL, (hS c hL).1, smul_zero, smul_zero, add_zero]

/-- 4. The same on the product sheet. -/
theorem a_knock_stable_linear_reading_holding_a_nonzero_product_array_holds_the_product_sheet {M : Type*}
    [AddCommGroup M] [Module ℝ M] (L : Raw →ₗ[ℝ] M)
    (hS : ∀ A : Raw, L A = 0 → L (knockFirst A) = 0 ∧ L (knockSecond A) = 0) (p : Raw) (hp : conjRead p = 0)
    (hp0 : p ≠ 0) (hL : L p = 0) (P : Raw) (hP : conjRead P = 0) : L P = 0 := by
  obtain ⟨α, β, e⟩ := a_nonzero_product_sheet_array_and_its_first_knock_span_the_product_sheet p P hp hp0 hP
  rw [e, map_add, map_smul, map_smul, hL, (hS p hL).1, smul_zero, smul_zero, add_zero]

/-- 5. If it sees a turn of both somewhere, it reads no nonzero product-sheet array as nought. -/
theorem seeing_a_turn_of_both_it_reads_no_nonzero_product_array_as_nought {M : Type*} [AddCommGroup M]
    [Module ℝ M] (L : Raw →ₗ[ℝ] M)
    (hS : ∀ A : Raw, L A = 0 → L (knockFirst A) = 0 ∧ L (knockSecond A) = 0)
    (hD : ∃ A : Raw, L (dbl A) ≠ L A) (p : Raw) (hp : conjRead p = 0) (hL : L p = 0) : p = 0 := by
  by_contra hp0
  obtain ⟨A, hA⟩ := hD
  apply hA
  have h := a_knock_stable_linear_reading_holding_a_nonzero_product_array_holds_the_product_sheet L hS p hp hp0 hL
    (A - dbl A) (a_raw_array_less_its_double_turn_lies_on_the_product_sheet A).1
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

/-- 6. The criterion: a knock-stable linear reading that merges some two arrays and sees a turn of both somewhere
reads two arrays alike exactly when their product readings agree. -/
theorem a_knock_stable_linear_reading_that_merges_two_arrays_and_sees_a_turn_of_both_reads_as_the_product_reading
    {M : Type*} [AddCommGroup M] [Module ℝ M] (L : Raw →ₗ[ℝ] M)
    (hS : ∀ A : Raw, L A = 0 → L (knockFirst A) = 0 ∧ L (knockSecond A) = 0)
    (hM : ∃ A B : Raw, A ≠ B ∧ L A = L B) (hD : ∃ A : Raw, L (dbl A) ≠ L A) (A B : Raw) :
    L A = L B ↔ prodRead A = prodRead B := by
  obtain ⟨A₀, B₀, hne, hAB⟩ := hM
  have hd : L (A₀ - B₀) = 0 := by rw [map_sub, hAB, sub_self]
  have hd0 : A₀ - B₀ ≠ 0 := sub_ne_zero.mpr hne
  have hdbl : L (dbl (A₀ - B₀)) = 0 := a_knock_stable_kernel_holds_the_double_turn L hS _ hd
  have hp : A₀ - B₀ - dbl (A₀ - B₀) = 0 :=
    seeing_a_turn_of_both_it_reads_no_nonzero_product_array_as_nought L hS hD _
      (a_raw_array_less_its_double_turn_lies_on_the_product_sheet _).1 (by rw [map_sub, hd, hdbl, sub_self])
  have heq : A₀ - B₀ = dbl (A₀ - B₀) := sub_eq_zero.mp hp
  have hc0 : A₀ - B₀ + dbl (A₀ - B₀) ≠ 0 := by
    rw [← heq]
    intro h
    apply hd0
    funext j l
    have := congrFun (congrFun h j) l
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at this ⊢
    linarith
  have hcL : L (A₀ - B₀ + dbl (A₀ - B₀)) = 0 := by rw [map_add, hd, hdbl, add_zero]
  have conjK := a_knock_stable_linear_reading_holding_a_nonzero_conjugate_array_holds_the_conjugate_sheet L hS _
    (a_raw_array_beside_its_double_turn_lies_on_the_conjugate_sheet _).1 hc0 hcL
  constructor
  · intro h
    have he : L (A - B) = 0 := by rw [map_sub, h, sub_self]
    have hpe : A - B - dbl (A - B) = 0 :=
      seeing_a_turn_of_both_it_reads_no_nonzero_product_array_as_nought L hS hD _
        (a_raw_array_less_its_double_turn_lies_on_the_product_sheet _).1
        (by rw [map_sub, he, a_knock_stable_kernel_holds_the_double_turn L hS _ he, sub_self])
    have h2 := (a_raw_array_less_its_double_turn_lies_on_the_product_sheet (A - B)).2
    have h0 : prodRead (0 : Raw) = 0 := by apply Complex.ext <;> simp [prodRead]
    rw [hpe, h0, the_product_reading_subtracts] at h2
    have h3 : prodRead A - prodRead B = 0 := (mul_eq_zero.mp h2.symm).resolve_left two_ne_zero
    exact sub_eq_zero.mp h3
  · intro h
    have := conjK (A - B) (by rw [the_product_reading_subtracts, h, sub_self])
    rwa [map_sub, sub_eq_zero] at this

/-- 7. The product reading is stable under the two knocks, merges two arrays and sees a turn of both. -/
theorem the_product_reading_is_knock_stable_merges_two_arrays_and_sees_a_turn_of_both :
    (∀ A : Raw, prodRead A = 0 → prodRead (knockFirst A) = 0 ∧ prodRead (knockSecond A) = 0) ∧
      (∃ A B : Raw, A ≠ B ∧ prodRead A = prodRead B) ∧ (∃ A : Raw, prodRead (dbl A) ≠ prodRead A) := by
  refine ⟨fun A h => ⟨by rw [the_first_knock_turns_the_product_reading, h, mul_zero],
    by rw [the_second_knock_turns_the_product_reading, h, mul_zero]⟩,
    ⟨![![1, 0], ![0, 1]], 0, ?_, ?_⟩, ⟨fun _ _ => 1, ?_⟩⟩
  · intro h
    have := congrFun (congrFun h 0) 0
    simp at this
  · apply Complex.ext <;> simp [prodRead]
  · rw [the_double_turn_reverses_the_product_reading]
    intro h
    have := congrArg Complex.im h
    simp [prodRead] at this
    linarith

/-- 7. The conjugate reading is stable and merges two arrays, but sees no turn of both. -/
theorem the_conjugate_reading_is_knock_stable_and_merges_two_arrays_but_sees_no_turn_of_both :
    (∀ A : Raw, conjRead A = 0 → conjRead (knockFirst A) = 0 ∧ conjRead (knockSecond A) = 0) ∧
      (∃ A B : Raw, A ≠ B ∧ conjRead A = conjRead B) ∧ (∀ A : Raw, conjRead (dbl A) = conjRead A) := by
  refine ⟨fun A h => ⟨by rw [the_first_knock_turns_the_conjugate_reading, h, mul_zero],
    by rw [the_second_knock_turns_the_conjugate_reading, h, mul_zero]⟩,
    ⟨![![1, 0], ![0, -1]], 0, ?_, ?_⟩, the_double_turn_keeps_the_conjugate_reading⟩
  · intro h
    have := congrFun (congrFun h 0) 0
    simp at this
  · apply Complex.ext <;> simp [conjRead]

end APFSib.RawSheets
