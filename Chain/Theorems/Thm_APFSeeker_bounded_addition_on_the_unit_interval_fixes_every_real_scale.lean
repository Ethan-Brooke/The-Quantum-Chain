/-
APF Foundation Ledger — private research, Seeker 313
name: APFSeeker_bounded_addition_on_the_unit_interval_fixes_every_real_scale
title: A dyadic bound forces scalar homogeneity without a continuity premise
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, master 35114ec.
statement: A dyadic bound forces scalar homogeneity without a continuity premise. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Seeker.Odds313

theorem interval (f : ℝ → ℝ)
    (bounds : ∀ a, 0 ≤ a → a ≤ 1 → 0 ≤ f a ∧ f a ≤ 1)
    (plus : ∀ a b, 0 ≤ a → 0 ≤ b → a+b ≤ 1 → f (a+b) = f a + f b)
    (a : ℝ) (a₀ : 0 ≤ a) (a₁ : a ≤ 1) : f a = a * f 1 := by
  have step (n : ℕ) : ∀ t, 0 ≤ t → t ≤ 1 →
      |f t - t * f 1| ≤ (1/2 : ℝ)^n := by
    induction n with
    | zero =>
      intro t l u
      rw [pow_zero,abs_le]
      obtain ⟨p,q⟩ := bounds t l u
      obtain ⟨r,s⟩ := bounds 1 zero_le_one le_rfl
      have up := mul_le_mul_of_nonneg_left s l
      constructor <;> linarith [mul_nonneg l r]
    | succ n ih =>
      intro t l u
      have witness : ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ f y - y * f 1 = 2 * (f t - t * f 1) := by
        by_cases h : t + t ≤ 1
        · refine ⟨t+t,add_nonneg l l,h,?_⟩
          rw [plus t t l l h]
          ring
        · have p := plus (t+t-1) (1-t) (by linarith) (by linarith) (by linarith)
          have q := plus t (1-t) l (by linarith) (by linarith)
          rw [show t+t-1+(1-t) = t by ring] at p
          rw [show t+(1-t) = 1 by ring] at q
          exact ⟨t+t-1,by linarith,by linarith,by linarith⟩
      obtain ⟨y,p,q,r⟩ := witness
      have b := ih y p q
      rw [r,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at b
      rw [pow_succ]
      linarith
  by_contra h
  obtain ⟨k,lt⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr (sub_ne_zero.mpr h))
    (by norm_num : (1/2 : ℝ) < 1)
  exact lt.not_ge (step k a a₀ a₁)

end Seeker.Odds313
