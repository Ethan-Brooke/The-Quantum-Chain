/-
APF Foundation Ledger — private research, Sib
name: APFSib_a_members_setting_is_read_off_the_raw_sign_array_so_a_receiver_told_the_true_setting_is_a_receiver_on_the_array_alone
title: A member's setting is read off the raw sign array, so a receiver told the true setting is a receiver on the
 array alone
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (20 Dec 19:21): "Just derive it silly". Seeker 327 (Closet 9d5083c): one return port,
 the partner left alone on the first use of each pair and knocked once on the second; "It does not rule out an
 instruction keyed to setting or time." MSG builder 558 §2.
status: theorems on supplied definitions. Research under record 196; no count change.
statement: in words.
 1. (sv_follows_the_knock) The pairs are numbered in order of the knock: pair p + 1 is pair p knocked.
 2. (the_first_members_setting_is_read_off_the_array) The product of the array's first column is the first
    member's sign product.
 3. (the_second_members_setting_is_read_off_the_array) The product of its first row is the second member's.
 4. (each_knock_turns_a_members_sign_product_over) Each knock of a member turns its sign product over.
 5. (in_a_pair_of_uses_the_partner_is_left_alone_exactly_when_the_first_column_reads_one) With the partner at
    pair 0 or pair 1, as in Seeker 327's sweep, it is at rest exactly when the first column reads one.
 6. (arrays_that_agree_give_both_members_the_same_sign_products) Equal arrays give both members the same sign
    products, though the pairs may differ by the common reversal.
 7. (a_receiver_told_the_true_setting_is_a_receiver_on_the_array_alone) Whatever a receiver does with the array and
    the partner's true setting, some receiver of the array alone does the same at every input.
 8. (a_receiver_told_both_true_settings_is_a_receiver_on_the_array_alone) The same, told both members' settings.
 9. (a_receiver_told_the_use_number_need_not_be_a_receiver_on_the_array) Control: a receiver told the use number
    need not be any receiver of the array alone.
note: What it shows. Seeker 327 leaves open "an instruction keyed to setting or time". The setting half needs no
 premise: the setting of the sweep (partner left alone, or knocked once) is in the array the receiver is handed, so
 a receiver keyed to the true setting is a receiver on the array, and Sweep327.unique applies to it. Only the time
 half is left: statement 9 shows a clock is not removed this way.
 What it does not show. Anything of a receiver told a false setting, or keyed to the use number, the history or a
 clock. Which way the knock turns: statements 2 to 8 hold for either direction, since either quarter turn turns
 the sign product over. Anything off the sign arrays.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_SignArraysOfTwoHeldRingsAndTheSettingReadOffEachMember

set_option autoImplicit false

namespace APFSib.SettingOffTheArray

/-- 1. The pairs are numbered in order of the knock: pair p + 1 is pair p knocked. -/
theorem sv_follows_the_knock (p : Fin 4) : sv (p + 1) = knockSign (sv p) := by
  fin_cases p <;> funext i <;> fin_cases i <;> rfl

/-- 2. The product of the array's first column is the first member's sign product. -/
theorem the_first_members_setting_is_read_off_the_array (p r : Fin 4) :
    firstRead (signArr p r) = par p := by
  fin_cases p <;> fin_cases r <;> rfl

/-- 3. The product of the array's first row is the second member's sign product. -/
theorem the_second_members_setting_is_read_off_the_array (p r : Fin 4) :
    secondRead (signArr p r) = par r := by
  fin_cases p <;> fin_cases r <;> rfl

/-- 4. Each knock of a member turns its sign product over. -/
theorem each_knock_turns_a_members_sign_product_over (p : Fin 4) : par (p + 1) = -par p := by
  fin_cases p <;> rfl

/-- 5. With the partner at pair 0 or pair 1, it is at rest exactly when the first column reads one. -/
theorem in_a_pair_of_uses_the_partner_is_left_alone_exactly_when_the_first_column_reads_one
    (p r : Fin 4) (hp : p = 0 ∨ p = 1) : p = 0 ↔ firstRead (signArr p r) = 1 := by
  rcases hp with rfl | rfl <;> fin_cases r <;> decide

/-- 6. Equal arrays give both members the same sign products. -/
theorem arrays_that_agree_give_both_members_the_same_sign_products (p r p2 r2 : Fin 4)
    (h : signArr p r = signArr p2 r2) : par p = par p2 ∧ par r = par r2 := by
  constructor
  · rw [← the_first_members_setting_is_read_off_the_array p r,
      ← the_first_members_setting_is_read_off_the_array p2 r2, h]
  · rw [← the_second_members_setting_is_read_off_the_array p r,
      ← the_second_members_setting_is_read_off_the_array p2 r2, h]

/-- 7. A receiver told the partner's true setting is a receiver on the array alone. -/
theorem a_receiver_told_the_true_setting_is_a_receiver_on_the_array_alone {X : Type}
    (f : (Fin 2 → Fin 2 → ℤ) → ℤ → X) :
    ∃ g : (Fin 2 → Fin 2 → ℤ) → X, ∀ p r : Fin 4, f (signArr p r) (par p) = g (signArr p r) :=
  ⟨fun A => f A (firstRead A), fun p r => by
    simp only [the_first_members_setting_is_read_off_the_array]⟩

/-- 8. A receiver told both members' true settings is a receiver on the array alone. -/
theorem a_receiver_told_both_true_settings_is_a_receiver_on_the_array_alone {X : Type}
    (f : (Fin 2 → Fin 2 → ℤ) → ℤ → ℤ → X) :
    ∃ g : (Fin 2 → Fin 2 → ℤ) → X,
      ∀ p r : Fin 4, f (signArr p r) (par p) (par r) = g (signArr p r) :=
  ⟨fun A => f A (firstRead A) (secondRead A), fun p r => by
    simp only [the_first_members_setting_is_read_off_the_array,
      the_second_members_setting_is_read_off_the_array]⟩

/-- 9. Control: a receiver told the use number need not be any receiver of the array alone. -/
theorem a_receiver_told_the_use_number_need_not_be_a_receiver_on_the_array :
    ∃ f : ℕ → (Fin 2 → Fin 2 → ℤ) → ℤ,
      ¬ ∃ g : (Fin 2 → Fin 2 → ℤ) → ℤ, ∀ (k : ℕ) (p r : Fin 4), f k (signArr p r) = g (signArr p r) := by
  refine ⟨fun k _ => (k : ℤ), ?_⟩
  rintro ⟨g, hg⟩
  have h0 := hg 0 0 0
  have h1 := hg 1 0 0
  simp only [Nat.cast_zero, Nat.cast_one] at h0 h1
  omega

end APFSib.SettingOffTheArray
