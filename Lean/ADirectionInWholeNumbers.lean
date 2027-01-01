/-
Paper 5, Proposition E: a question that the model asks, worked out with its error.

A question on two places asks for a direction `(c, s)`. The model has whole numbers only. For every whole number `D` it asks for a direction made of the whole numbers `D² - p²` and `2 D p`, which is a direction
exactly, and no chance is then off by more than `1 / D`.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

open Complex

namespace PaperFive

/-- two directions, and a state asked for each -/
theorem two_directions {c s C S : ℝ} (h : c ^ 2 + s ^ 2 = 1) (H : C ^ 2 + S ^ 2 = 1) (u v : ℂ) (one : normSq u + normSq v = 1) :
    (normSq (c * u + s * v) - normSq (C * u + S * v)) ^ 2 ≤ (c - C) ^ 2 + (s - S) ^ 2 := by
  have e : ∀ a b : ℝ, normSq (a * u + b * v) = a ^ 2 * normSq u + b ^ 2 * normSq v + 2 * a * b * (u.re * v.re + u.im * v.im) := fun a b => by
    simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]; ring
  set x := normSq u; set y := normSq v
  set r := 2 * (u.re * v.re + u.im * v.im) with hr
  have hx : x = u.re ^ 2 + u.im ^ 2 := by simp only [x, normSq_apply]; ring
  have hy : y = v.re ^ 2 + v.im ^ 2 := by simp only [y, normSq_apply]; ring
  have q : (x - y) ^ 2 + r ^ 2 ≤ 1 := by
    have : r ^ 2 ≤ 4 * (x * y) := by rw [hx, hy, hr]; nlinarith [sq_nonneg (u.re * v.im - u.im * v.re)]
    nlinarith
  have d : normSq (c * u + s * v) - normSq (C * u + S * v) = (c ^ 2 - C ^ 2) * (x - y) + (c * s - C * S) * r := by
    rw [e, e, hr]; linear_combination y * (h - H)
  have k : (c ^ 2 - C ^ 2) ^ 2 + (c * s - C * S) ^ 2 = (c * S - s * C) ^ 2 := by
    have hs : s ^ 2 = 1 - c ^ 2 := by linarith
    have hS : S ^ 2 = 1 - C ^ 2 := by linarith
    ring_nf; rw [hs, hS]; ring
  have w : (c * S - s * C) ^ 2 ≤ (c - C) ^ 2 + (s - S) ^ 2 := by
    have i : (c * S - s * C) ^ 2 = 1 - (c * C + s * S) ^ 2 := by linear_combination (C ^ 2 + S ^ 2) * h + H
    have j : (c - C) ^ 2 + (s - S) ^ 2 = 2 - 2 * (c * C + s * S) := by linear_combination h + H
    rw [i, j]; nlinarith [sq_nonneg (c * C + s * S - 1)]
  rw [d]
  calc _ ≤ ((c ^ 2 - C ^ 2) ^ 2 + (c * s - C * S) ^ 2) * ((x - y) ^ 2 + r ^ 2) := by nlinarith [sq_nonneg ((c ^ 2 - C ^ 2) * r - (c * s - C * S) * (x - y))]
    _ ≤ ((c ^ 2 - C ^ 2) ^ 2 + (c * s - C * S) ^ 2) * 1 := mul_le_mul_of_nonneg_left q (by positivity)
    _ ≤ _ := by rw [mul_one, k]; exact w

/-- **A direction in whole numbers.** Let `(c, s)` be a direction in the first quarter and `D` a whole number that is not zero. Then there is a whole number `p ≤ D` such that `D² - p²` and `2 D p` make a direction
exactly, with the length `D² + p²`, and for every state the chance of the answer differs from that of `(c, s)` by at most `1 / D` -/
theorem a_direction_in_whole_numbers {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (c0 : 0 ≤ c) (s0 : 0 ≤ s) (D : ℕ) (D0 : 0 < D) : ∃ p : ℕ, p ≤ D ∧
    ((D : ℤ) ^ 2 - p ^ 2) ^ 2 + (2 * D * p) ^ 2 = ((D : ℤ) ^ 2 + p ^ 2) ^ 2 ∧
    ∀ u v : ℂ, normSq u + normSq v = 1 →
      |normSq (c * u + s * v) - normSq (((D : ℂ) ^ 2 - p ^ 2) * u + (2 * D * p : ℂ) * v) / ((D : ℝ) ^ 2 + p ^ 2) ^ 2| ≤ 1 / D := by
  have DR : (0 : ℝ) < D := by exact_mod_cast D0
  have c1 : c ≤ 1 := by nlinarith
  let t := s / (1 + c)
  have n : (0 : ℝ) < 1 + c := by linarith
  have t0 : 0 ≤ t := div_nonneg s0 n.le
  have t1 : t ≤ 1 := (div_le_one n).2 (by nlinarith)
  have tt : t ^ 2 = (1 - c) / (1 + c) := by simp only [t]; rw [div_pow, div_eq_div_iff (by positivity) n.ne']; linear_combination (1 + c) * h
  have tc : c = (1 - t ^ 2) / (1 + t ^ 2) := by rw [tt]; field_simp; ring
  have ts : s = 2 * t / (1 + t ^ 2) := by rw [tt]; simp only [t]; field_simp; ring
  -- the whole number next to `t D`
  let z := round (t * D)
  have zr : |t * D - z| ≤ 1 / 2 := abs_sub_round _
  have z0 : 0 ≤ z := by
    by_contra neg; push Not at neg
    have : (z : ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
    have := (abs_le.1 zr).2; nlinarith [mul_nonneg t0 DR.le]
  have z1 : z ≤ D := by
    by_contra big; push Not at big
    have : ((D : ℤ) : ℝ) + 1 ≤ z := by exact_mod_cast (by omega : (D : ℤ) + 1 ≤ z)
    push_cast at this
    have := (abs_le.1 zr).1; nlinarith
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le z0
  refine ⟨p, by exact_mod_cast hp ▸ z1, by ring, fun u v one => ?_⟩
  rw [hp] at zr; push_cast at zr
  let q : ℝ := p / D
  have near : (t - q) ^ 2 ≤ (1 / (2 * D)) ^ 2 := by
    have : |t - q| ≤ 1 / (2 * D) := by
      rw [show t - q = (t * D - p) / D by simp only [q]; field_simp, abs_div, abs_of_pos DR, div_le_iff₀ DR]
      calc _ ≤ (1 : ℝ) / 2 := zr
        _ = _ := by field_simp
    exact sq_le_sq' (by linarith [(abs_le.1 this).1]) (abs_le.1 this).2
  let C : ℝ := (1 - q ^ 2) / (1 + q ^ 2); let S : ℝ := 2 * q / (1 + q ^ 2)
  have CS : C ^ 2 + S ^ 2 = 1 := by simp only [C, S]; field_simp; ring
  have W : (0 : ℝ) < (D : ℝ) ^ 2 + p ^ 2 := by positivity
  have hC : C = ((D : ℝ) ^ 2 - p ^ 2) / ((D : ℝ) ^ 2 + p ^ 2) := by simp only [C, q]; field_simp
  have hS : S = 2 * D * p / ((D : ℝ) ^ 2 + p ^ 2) := by simp only [S, q]; field_simp
  have same : normSq (((D : ℂ) ^ 2 - p ^ 2) * u + (2 * D * p : ℂ) * v) / ((D : ℝ) ^ 2 + p ^ 2) ^ 2 = normSq (C * u + S * v) := by
    have : ((D : ℂ) ^ 2 - p ^ 2) * u + (2 * D * p : ℂ) * v = (((D : ℝ) ^ 2 + p ^ 2 : ℝ) : ℂ) * (C * u + S * v) := by
      have Wc : (((D : ℝ) ^ 2 + p ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 W.ne'
      rw [hC, hS]; push_cast at Wc ⊢; field_simp
    rw [this, normSq_mul, normSq_ofReal, div_eq_iff (by positivity)]; ring
  rw [same]
  have far := two_directions h CS u v one
  have chord : (c - C) ^ 2 + (s - S) ^ 2 ≤ 4 * (t - q) ^ 2 := by
    have : (c - C) ^ 2 + (s - S) ^ 2 = 4 * (t - q) ^ 2 / ((1 + t ^ 2) * (1 + q ^ 2)) := by rw [tc, ts]; simp only [C, S]; field_simp; ring
    rw [this]
    exact div_le_self (by positivity) (by nlinarith [sq_nonneg t, sq_nonneg q, mul_nonneg (sq_nonneg t) (sq_nonneg q)])
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ _ := far
    _ ≤ _ := chord
    _ ≤ 4 * (1 / (2 * D)) ^ 2 := by linarith
    _ = (1 / D) ^ 2 := by field_simp; ring

end PaperFive

#print axioms PaperFive.two_directions
#print axioms PaperFive.a_direction_in_whole_numbers
