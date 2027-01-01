/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalPage
import Mathlib.Tactic.IntervalCases

/-!
**Why a ring has two memories.**

Take a loop of memories, any number of them, with one twist: at each step every memory passes its bit to the next, and the last passes its on turned over. Ask that a place in the loop be one complex number, that a step
multiply it by a fixed number, and that the count of outputs alike be a constant and the real part of a product. Then there are two memories and the step is a quarter turn, or there is one memory and the number is real.
-/

set_option autoImplicit false

namespace Minimal.WhyTwo

open Complex

variable {k : ℕ}

/-- **one step of a loop of `k + 1` memories with one twist** -/
def pass (x : Fin (k + 1) → Bool) : Fin (k + 1) → Bool := Fin.cons (!x (Fin.last k)) fun i : Fin k => x i.castSucc

/-- the place after `d` steps from all marked -/
def place (k d : ℕ) : Fin (k + 1) → Bool := pass^[d] fun _ => true

/-- how many outputs are alike -/
def same (x y : Fin (k + 1) → Bool) : ℕ := (Finset.univ.filter fun i => x i = y i).card

/-- with two memories it is the paper's turn -/
theorem with_two_it_is_the_turn (p q : Bool) : pass ![p, q] = ![!q, p] := by
  funext i; fin_cases i <;> rfl

theorem place_succ (d : ℕ) : place k (d + 1) = pass (place k d) := Function.iterate_succ_apply' _ _ _

/-- after `d` steps the first `d` are blank -/
theorem place_is : ∀ d ≤ k + 1, ∀ i : Fin (k + 1), place k d i = decide (d ≤ (i : ℕ))
  | 0, _, i => by simp [place]
  | d + 1, h, i => by
    rw [place_succ, pass]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero, place_is d (by omega)]; simp; omega
    · rw [Fin.cons_succ, place_is d (by omega)]; simp

theorem pass_not (x : Fin (k + 1) → Bool) : pass (fun i => !x i) = fun i => !pass x i := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [pass]

/-- once round, every output is turned over -/
theorem once_round : ∀ d, place k (k + 1 + d) = fun i => !place k d i
  | 0 => funext fun i => by rw [add_zero, place_is _ le_rfl]; have := i.isLt; simp [place]; omega
  | d + 1 => by rw [← add_assoc, place_succ, once_round d, pass_not, place_succ]

/-- **twice the number of memories is the number of places:** home after `2 (k + 1)` steps, and not before -/
theorem twice_round : place k (2 * (k + 1)) = place k 0 ∧ ∀ d, 0 < d → d < 2 * (k + 1) → place k d ≠ place k 0 := by
  refine ⟨?_, fun d h0 h1 e => ?_⟩
  · rw [show 2 * (k + 1) = k + 1 + (k + 1) by ring, once_round]; funext i; rw [show place k (k + 1) i = !place k 0 i from congrFun (once_round 0) i]; simp
  · by_cases h : d ≤ k + 1
    · have t := congrFun e 0; rw [place_is d h] at t
      have : d ≤ 0 := of_decide_eq_true t
      omega
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le h)
      have t : (!place k c (Fin.last k)) = true := (congrFun (once_round c) _).symm.trans (congrFun e (Fin.last k))
      rw [place_is c (by omega)] at t
      have : ¬ c ≤ k := by simpa using t
      omega

theorem same_start (d : ℕ) (h : d ≤ k + 1) : same (place k 0) (place k d) = k + 1 - d := by
  have e : (Finset.univ.filter fun i : Fin (k + 1) => place k 0 i = place k d i) = Finset.univ.filter fun i : Fin (k + 1) => d ≤ (i : ℕ) := Finset.filter_congr fun i _ => by rw [place_is d h]; simp [place]
  rw [same, e]
  have q : (Finset.univ.filter fun i : Fin (k + 1) => (i : ℕ) < d).card = d := (Fin.card_filter_val_lt (n := k + 1) (m := d)).trans (min_eq_right h)
  have t := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k + 1)))) fun i => (i : ℕ) < d
  rw [Finset.card_univ, Fintype.card_fin, q, show (Finset.univ.filter fun i : Fin (k + 1) => ¬ (i : ℕ) < d) = Finset.univ.filter fun i : Fin (k + 1) => d ≤ (i : ℕ) from Finset.filter_congr fun i _ => Nat.not_lt] at t
  exact Nat.eq_sub_of_add_eq' t

theorem same_self (x : Fin (k + 1) → Bool) : same x x = k + 1 := by simp [same]

/-- **The theorem.** Let the place after `d` steps have the number `c ^ d * v`, and let the outputs alike be a constant and the real part of a product. Then there is one memory and a step is `-1`, or there are two and a step is `i` or `-i` -/
theorem one_number (z : ℝ) (v c : ℂ) (h : ∀ d e, (same (place k d) (place k e) : ℝ) = z + (star (c ^ d * v) * (c ^ e * v)).re) :
    (k = 0 ∧ c = -1) ∨ (k = 1 ∧ (c = I ∨ c = -I)) := by
  set s := normSq v with hs
  have a0 : (k : ℝ) + 1 = z + s := by have := h 0 0; rw [same_self] at this; simpa [mul_re, normSq_apply, hs] using this
  have a11 : (k : ℝ) + 1 = z + normSq c * s := by
    have := h 1 1; rw [same_self, show star (c ^ 1 * v) * (c ^ 1 * v) = ((normSq c * s : ℝ) : ℂ) by rw [hs, ← normSq_mul, normSq_eq_conj_mul_self, pow_one]; rfl, ofReal_re] at this
    exact_mod_cast this
  have a : ∀ d ≤ k + 1, ((k : ℝ) + 1 - d) = z + s * (c ^ d).re := fun d hd => by
    have := h 0 d
    rw [same_start d hd, show star (c ^ 0 * v) * (c ^ d * v) = (s : ℂ) * c ^ d by rw [hs, normSq_eq_conj_mul_self, pow_zero, one_mul]; show (starRingEnd ℂ) v * _ = _; ring, re_ofReal_mul] at this
    rw [← this, Nat.cast_sub hd]; push_cast; ring
  have a1 := a 1 (by omega); rw [pow_one] at a1; push_cast at a1
  have s0 : s ≠ 0 := fun e => by rw [e] at a0 a1; linarith
  have c1 : normSq c = 1 := by have : (normSq c - 1) * s = 0 := by linarith
                               rcases mul_eq_zero.1 this with e | e; exacts [by linarith, absurd e s0]
  have ne : c.re ≠ 1 := fun e => by rw [e] at a1; linarith
  have rec' : ∀ d, (c ^ (d + 2)).re = 2 * c.re * (c ^ (d + 1)).re - (c ^ d).re := fun d => by
    have q : c * c = (2 * c.re : ℝ) * c - 1 := by
      rw [normSq_apply] at c1; apply Complex.ext <;> simp <;> nlinarith
    rw [show c ^ (d + 2) = (c * c) * c ^ d by ring, q, show ((2 * c.re : ℝ) * c - 1) * c ^ d = ((2 * c.re : ℝ) : ℂ) * c ^ (d + 1) - c ^ d by ring, sub_re, re_ofReal_mul]
  have mid : ∀ d, d + 2 ≤ k + 1 → z = (k : ℝ) + 1 - (d + 1) := fun d hd => by
    have e0 := a d (by omega); have e1 := a (d + 1) (by omega); have e2 := a (d + 2) hd
    rw [rec' d] at e2; push_cast at e1 e2
    have : (1 - c.re) * ((k : ℝ) + 1 - (d + 1) - z) = 0 := by
      have t : s * (c ^ (d + 1)).re = (k : ℝ) + 1 - (d + 1) - z := by linarith
      have u : s * (2 * c.re * (c ^ (d + 1)).re - (c ^ d).re) = 2 * c.re * (s * (c ^ (d + 1)).re) - s * (c ^ d).re := by ring
      rw [u, t] at e2; linarith
    rcases mul_eq_zero.1 this with e | e; exacts [absurd (by linarith) ne, by linarith]
  have k1 : k ≤ 1 := by
    by_contra q
    have e0 := mid 0 (by omega); have e1 := mid 1 (by omega); push_cast at e0 e1; linarith
  have sq : c.re * c.re + c.im * c.im = 1 := by rw [normSq_apply] at c1; exact c1
  interval_cases k
  · left; refine ⟨rfl, ?_⟩
    have two := h 0 2
    rw [show place 0 2 = place 0 0 from twice_round.1, same_self, show star (c ^ 0 * v) * (c ^ 2 * v) = (s : ℂ) * c ^ 2 by rw [hs, normSq_eq_conj_mul_self, pow_zero, one_mul]; show (starRingEnd ℂ) v * _ = _; ring, re_ofReal_mul] at two
    push_cast at two a0
    have r2 : (c ^ 2).re = 1 := by have : s * ((c ^ 2).re - 1) = 0 := by linarith
                                   rcases mul_eq_zero.1 this with e | e; exacts [absurd e s0, by linarith]
    have r3 : c.re * c.re - c.im * c.im = 1 := by simpa [pow_two, mul_re] using r2
    have im0 : c.im = 0 := by nlinarith
    have : (c.re - 1) * (c.re + 1) = 0 := by rw [im0] at sq; linarith
    rcases mul_eq_zero.1 this with e | e
    · exact absurd (by linarith) ne
    · exact Complex.ext (by simp; linarith) (by simp [im0])
  · right; refine ⟨rfl, ?_⟩
    have e0 := mid 0 le_rfl; push_cast at e0 a1
    have re0 : c.re = 0 := by have : s * c.re = 0 := by linarith
                              exact (mul_eq_zero.1 this).resolve_left s0
    have : (c.im - 1) * (c.im + 1) = 0 := by rw [re0] at sq; linarith
    rcases mul_eq_zero.1 this with e | e
    · left; exact Complex.ext (by simp [re0]) (by simp; linarith)
    · right; exact Complex.ext (by simp [re0]) (by simp; linarith)

/-- and with two it is so -/
theorem two_will_do : ∃ (z : ℝ) (v : ℂ), ∀ d e, (same (place 1 d) (place 1 e) : ℝ) = z + (star (I ^ d * v) * (I ^ e * v)).re := by
  refine ⟨1, 1, fun d e => ?_⟩
  have per : ∀ d, place 1 (d + 4) = place 1 d := fun d => by
    rw [show d + 4 = 1 + 1 + (1 + 1 + d) by ring, once_round, once_round]; simp
  have red : ∀ d, place 1 d = place 1 (d % 4) := fun d => by
    conv_lhs => rw [← Nat.mod_add_div d 4]
    generalize d / 4 = q
    induction q with
    | zero => rfl
    | succ q ih => rw [show d % 4 + 4 * (q + 1) = d % 4 + 4 * q + 4 by ring, per, ih]
  have pw : ∀ d : ℕ, I ^ d = I ^ (d % 4) := fun d => by conv_lhs => rw [← Nat.mod_add_div d 4, pow_add, pow_mul, I_pow_four, one_pow, mul_one]
  rw [red d, red e, pw d, pw e]
  have hd := Nat.mod_lt d (show 0 < 4 by norm_num); have he := Nat.mod_lt e (show 0 < 4 by norm_num)
  generalize d % 4 = a at *; generalize e % 4 = b at *
  interval_cases a <;> interval_cases b <;>
    (rw [show ∀ x y, (same (place 1 x) (place 1 y) : ℝ) = ((same (place 1 x) (place 1 y) : ℕ) : ℝ) from fun _ _ => rfl]
     first
      | (rw [show same (place 1 _) (place 1 _) = 2 from by decide]; simp [pow_succ]; try norm_num)
      | (rw [show same (place 1 _) (place 1 _) = 1 from by decide]; simp [pow_succ])
      | (rw [show same (place 1 _) (place 1 _) = 0 from by decide]; simp [pow_succ]; try norm_num))

/-- **with three, there are two families that never meet:** each scores with itself, and however the one is turned it has no score with the other. A score is twice the outputs alike, less three -/
theorem with_three_it_falls_apart : (∀ t < 6, ∑ a ∈ ({0, 1} : Finset ℕ), ∑ b ∈ ({0, 2, 4} : Finset ℕ), (2 * (same (place 2 (a + t)) (place 2 b) : ℤ) - 3) = 0) ∧
    ∑ a ∈ ({0, 1} : Finset ℕ), ∑ b ∈ ({0, 1} : Finset ℕ), (2 * (same (place 2 a) (place 2 b) : ℤ) - 3) = 8 ∧
    ∑ a ∈ ({0, 2, 4} : Finset ℕ), ∑ b ∈ ({0, 2, 4} : Finset ℕ), (2 * (same (place 2 a) (place 2 b) : ℤ) - 3) = 3 := by decide

end Minimal.WhyTwo
#print axioms Minimal.WhyTwo.one_number
#print axioms Minimal.WhyTwo.two_will_do
#print axioms Minimal.WhyTwo.twice_round
#print axioms Minimal.WhyTwo.with_three_it_falls_apart
