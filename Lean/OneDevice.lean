/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import PassedThereAndBack

/-!
**One device used again and again: when its answers don't depend on one another.**
`p w` is how often the answers `w` come one after another, in the long run, counted from every place in the series. So `p` stays the same if an answer is left out at either end and summed over.
Two tests are enough (`each_by_itself`). *The order test:* two answers that come one after the other may be exchanged, whatever comes later. *The repeat test:* no answer is followed by itself more often than its share says.
Then every row of answers comes as often as the shares, multiplied.
How it goes. By the order test the first answer tells as much of what comes later at every distance. So over `n` answers what they tell grows as `n`. If no answer repeats too often, the spread of their number grows no faster than the root of `n`. So they tell nothing.
-/
set_option autoImplicit false

namespace Minimal.Stages.Own.OneDevice
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- how often each row of answers comes in a series, counted from every place -/
structure Series (p : List α → ℝ) : Prop where
  nonneg : ∀ w, 0 ≤ p w
  all : p [] = 1
  first : ∀ w, ∑ b, p (b :: w) = p w
  last : ∀ w, ∑ b, p (w ++ [b]) = p w

/-- how much more often `a` comes before `w` than its share says -/
def more (p : List α → ℝ) (a : α) (w : List α) : ℝ := p (a :: w) - p [a] * p w
/-- one for `a` and nought for the others, less the share of `a` -/
def pt (p : List α → ℝ) (a b : α) : ℝ := (if b = a then 1 else 0) - p [a]
/-- the points of `n` answers, and `t` besides, before `w` -/
def U (p : List α → ℝ) (a : α) : ℕ → List α → ℝ → ℝ
  | 0, w, t => t * p w
  | n + 1, w, t => ∑ b, U p a n (b :: w) (t + pt p a b)
/-- and their square -/
def V (p : List α → ℝ) (a : α) : ℕ → List α → ℝ → ℝ
  | 0, w, t => t ^ 2 * p w
  | n + 1, w, t => ∑ b, V p a n (b :: w) (t + pt p a b)

variable {p : List α → ℝ}

theorem pt_sum (f : α → ℝ) (a : α) : ∑ b, pt p a b * f b = f a - p [a] * ∑ b, f b := by
  simp only [pt, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]

section
variable (h : Series p) (a : α)
include h

theorem U_is (order : ∀ a b w, p (a :: b :: w) = p (b :: a :: w)) (n : ℕ) : ∀ w t, U p a n w t = t * p w + n * more p a w := by
  induction n with
  | zero => intro w t; simp [U]
  | succ n ih =>
    intro w t
    have m : ∑ b, more p a (b :: w) = more p a w := by
      simp only [more, Finset.sum_sub_distrib, ← Finset.mul_sum, h.first, order a]
    simp only [U, ih, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, m, h.first, pt_sum fun b => p (b :: w)]
    unfold more; push_cast; ring

theorem V_moved (n : ℕ) : ∀ w t s, V p a n w (t + s) = V p a n w t + 2 * s * U p a n w t + s ^ 2 * p w := by
  induction n with
  | zero => intro w t s; simp only [V, U]; ring
  | succ n ih =>
    intro w t s
    simp only [V, U]
    rw [Finset.mul_sum, ← h.first w, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [show t + s + pt p a b = t + pt p a b + s by ring, ih]

theorem V_nonneg (n : ℕ) : ∀ w t, 0 ≤ V p a n w t := by
  induction n with
  | zero => intro w t; exact mul_nonneg (sq_nonneg t) (h.nonneg w)
  | succ n ih => intro w t; exact Finset.sum_nonneg fun b _ => ih _ _

theorem V_last (n : ℕ) : ∀ w t, ∑ b, V p a n (w ++ [b]) t = V p a n w t := by
  induction n with
  | zero => intro w t; simp only [V, ← Finset.mul_sum, h.last]
  | succ n ih => intro w t; simp only [V]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => ih (b :: w) _

theorem V_most (n : ℕ) (t : ℝ) (w : List α) : V p a n w t ≤ V p a n [] t := by
  induction w using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton w b ih => exact (Finset.single_le_sum (f := fun b => V p a n (w ++ [b]) t) (fun b _ => V_nonneg h a n _ t) (Finset.mem_univ b)).trans ((V_last h a n w t).le.trans ih)

omit [DecidableEq α] in
theorem at_most_one (w : List α) : p w ≤ 1 := by
  induction w using List.reverseRecOn with
  | nil => exact h.all.le
  | append_singleton w b ih => exact (Finset.single_le_sum (f := fun b => p (w ++ [b])) (fun b _ => h.nonneg _) (Finset.mem_univ b)).trans ((h.last w).le.trans ih)

theorem V_grows (order : ∀ a b w, p (a :: b :: w) = p (b :: a :: w)) (again : p [a, a] ≤ p [a] ^ 2) (n : ℕ) : V p a n [] 0 ≤ n := by
  induction n with
  | zero => simp [V]
  | succ n ih =>
    have e : V p a (n + 1) [] 0 = V p a n [] 0 + 2 * n * more p a [a] + (p [a] - p [a] ^ 2) := by
      have k : ∀ b, V p a n [b] (0 + pt p a b) = V p a n ([] ++ [b]) 0 + 2 * n * (pt p a b * more p a [b]) + pt p a b * (pt p a b * p [b]) := fun b => by
        rw [V_moved h a n, U_is h a order n]; simp only [List.nil_append]; ring
      have m0 : ∑ b, more p a [b] = 0 := by
        have := h.first [a]; simp only [more, Finset.sum_sub_distrib, ← Finset.mul_sum, order a, this, h.first [], h.all]; ring
      simp only [V, k, Finset.sum_add_distrib, V_last h a n, ← Finset.mul_sum]
      rw [pt_sum fun b => more p a [b], m0, pt_sum fun b => pt p a b * p [b], pt_sum fun b => p [b], h.first [], h.all]
      simp only [pt, if_true]; ring
    have m : more p a [a] ≤ 0 := by unfold more; nlinarith
    have q := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (neg_nonneg.2 m)
    rw [e]; push_cast; nlinarith [at_most_one h [a], h.nonneg [a], sq_nonneg (p [a])]

/-- **an answer tells nothing of what comes later** -/
theorem tells_nothing (order : ∀ a b w, p (a :: b :: w) = p (b :: a :: w)) (again : p [a, a] ≤ p [a] ^ 2) (w : List α) : p (a :: w) = p [a] * p w := by
  have bound : ∀ n : ℕ, (n * more p a w) ^ 2 ≤ n := fun n => by
    have u := U_is h a order n w 0
    rw [zero_mul, zero_add] at u
    have v := V_nonneg h a n w (0 + -(n * more p a w))
    rw [V_moved h a n, u] at v
    nlinarith [V_most h a n 0 w, V_grows h a order again n, mul_nonneg (sq_nonneg (n * more p a w)) (sub_nonneg.2 (at_most_one h w))]
  by_contra ne
  have m0 : 0 < more p a w ^ 2 := by have : more p a w ≠ 0 := fun e => ne (sub_eq_zero.1 e); positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / more p a w ^ 2)
  have n0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  rw [div_lt_iff₀ m0] at hn
  have := bound n; nlinarith
end

/-- **Two tests are enough.** If two answers one after the other may be exchanged, whatever comes later, and if no answer is followed by itself more often than its share says, then every row of answers comes as often as the shares, multiplied. And where that is so, both tests are passed -/
theorem each_by_itself (h : Series p) : ((∀ a b w, p (a :: b :: w) = p (b :: a :: w)) ∧ ∀ a, p [a, a] ≤ p [a] ^ 2) ↔ ∀ w, p w = (w.map fun a => p [a]).prod := by
  constructor
  · rintro ⟨order, again⟩ w
    induction w with
    | nil => simpa using h.all
    | cons a w ih => rw [tells_nothing h a order (again a) w, ih]; simp
  · intro e
    refine ⟨fun a b w => ?_, fun a => ?_⟩
    · rw [e, e]; simp only [List.map_cons, List.prod_cons]; ring
    · rw [e]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; exact (pow_two (p [a])).ge
end Minimal.Stages.Own.OneDevice
#print axioms Minimal.Stages.Own.OneDevice.each_by_itself
