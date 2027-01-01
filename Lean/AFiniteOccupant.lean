/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import TheCalculusOnRows
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A finite occupant has relative frequencies

An occupant with finitely many states and one rule returns to a state that it has had before, and from then on it
repeats itself. It follows that the relative frequency of an answer exists. This is a theorem and not an assumption.

* `it_has_a_how_often`: each course that is performed again and again has a relative frequency for each answer, and this
  frequency is a ratio of two whole numbers counted in one period.
* `least_share`: a run with at most `L` ways has no nonzero Born share smaller than `1 / L²`.
* `one_third_and_one_fifth`: an example that distinguishes counting ways from Born's rule.
-/

set_option autoImplicit false

section
open Matrix Complex Filter Topology

namespace Paper50.InMarks

open Paper50.OneDrawing (Act way several ids ids_several)

variable {n : ℕ}

/-! ## Counting ways is not Born's rule -/

/-- One way at the first strip and two equal ways at the second. -/
def oneAndTwo : Moments 2 := ![[(true, true)], [(true, true), (true, true)]]

/-- **Counting ways is not Born's rule.** In this run the first strip has one third of the ways. Its squared amplitude
is one fifth of the total. -/
theorem one_third_and_one_fifth : oneAndTwo.amplitude ≠ 0 ∧
    ((oneAndTwo 0).length : ℝ) / ∑ b, ((oneAndTwo b).length : ℝ) = 1 / 3 ∧
    ‖oneAndTwo.amplitude 0‖ ^ 2 / ∑ b, ‖oneAndTwo.amplitude b‖ ^ 2 = 1 / 5 := by
  have a0 : oneAndTwo.amplitude 0 = 1 + I := by simp [oneAndTwo, Moments.amplitude, z]
  have a1 : oneAndTwo.amplitude 1 = 2 * (1 + I) := by simp [oneAndTwo, Moments.amplitude, z]; ring
  have n0 : ‖(1 + I : ℂ)‖ ^ 2 = 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have := congrFun h 0
    rw [a0] at this
    have := congrArg Complex.re this
    simp at this
  · simp [oneAndTwo, Fin.sum_univ_two]; norm_num
  · rw [Fin.sum_univ_two, a0, a1, norm_mul, mul_pow, n0]; norm_num

end Paper50.InMarks
end

section
open Matrix Complex Filter Topology

namespace Paper50.InMarks

open Paper50.OneDrawing (Act ids)

variable {n : ℕ}

/-! ## The Born share of a strip -/

/-- The squared modulus of the amplitude at `c`, divided by the sum over all strips. -/
noncomputable def sq (M : Moments n) (c : Fin n) : ℝ := ‖M.amplitude c‖ ^ 2 / ∑ b, ‖M.amplitude b‖ ^ 2

theorem sum_pos {M : Moments n} (h : M.amplitude ≠ 0) : 0 < ∑ b, ‖M.amplitude b‖ ^ 2 := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 h
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨c, Finset.mem_univ _, by have := norm_pos_iff.2 hc; positivity⟩

end Paper50.InMarks
end

section
open Filter Topology

namespace Paper50.InMarks

/-! ## A finite occupant is eventually periodic -/

section round
variable {X : Type} (step : X → X) (start : X)

theorem goes_round (a p : ℕ) (e : at_time step start (a + p) = at_time step start a) (t : ℕ) (h : a ≤ t) :
    at_time step start (t + p) = at_time step start t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have f : ∀ m, at_time step start (m + k) = step^[k] (at_time step start m) := fun m => by
    rw [at_time, at_time, ← Function.iterate_add_apply, Nat.add_comm]
  rw [show a + k + p = a + p + k by ring, f, f, e]

theorem comes_round [Finite X] : ∃ a p : ℕ, 0 < p ∧ at_time step start (a + p) = at_time step start a := by
  obtain ⟨x, y, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite (at_time step start)
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · exact ⟨x, y - x, by omega, by rw [Nat.add_sub_cancel' h.le]; exact e.symm⟩
  · exact ⟨y, x - y, by omega, by rw [Nat.add_sub_cancel' h.le]; exact e⟩

theorem moments_succ (P : X → Bool) (T : ℕ) :
    moments step start P (T + 1) = moments step start P T + if P (at_time step start T) = true then 1 else 0 := by
  rw [moments, moments, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem moments_round (P : X → Bool) {a p : ℕ} (e : at_time step start (a + p) = at_time step start a) (j : ℕ) :
    ∀ m, moments step start P (a + j * p + m) = moments step start P (a + m)
      + j * (moments step start P (a + p) - moments step start P a) := by
  have mono : ∀ T, moments step start P T ≤ moments step start P (T + 1) := fun T => by rw [moments_succ]; omega
  have le : moments step start P a ≤ moments step start P (a + p) := monotone_nat_of_le_succ mono (Nat.le_add_right a p)
  have one : ∀ m, moments step start P (a + p + m) = moments step start P (a + m)
      + (moments step start P (a + p) - moments step start P a) := by
    intro m
    induction m with
    | zero => simp; omega
    | succ m ih =>
      rw [← add_assoc, moments_succ, ih, ← add_assoc, moments_succ,
        show a + p + m = a + m + p by ring, goes_round step start a p e (a + m) (Nat.le_add_right a m)]
      ring
  induction j with
  | zero => intro m; simp
  | succ j ih =>
    intro m
    rw [show a + (j + 1) * p + m = a + j * p + (p + m) by ring, ih, show a + (p + m) = a + p + m by ring, one]
    ring

/-- Over a long time the states with the property `P` occur at a constant rate, which is the number of them in one
period divided by the length of the period. -/
theorem steady (P : X → Bool) {a p : ℕ} (p0 : 0 < p) (e : at_time step start (a + p) = at_time step start a) :
    Tendsto (fun T : ℕ => (moments step start P T : ℝ) / T) atTop
      (𝓝 (((moments step start P (a + p) - moments step start P a : ℕ) : ℝ) / p)) := by
  set r := moments step start P (a + p) - moments step start P a with hr
  -- the count differs from the linear function by at most `a + p`, up to the factor `p`
  have near : ∀ T : ℕ, |(p : ℝ) * moments step start P T - r * T| ≤ p * (a + p) + r * (a + p) := by
    intro T
    have bound : ∀ m, moments step start P m ≤ m := fun m => by
      rw [moments]; exact (Finset.card_filter_le _ _).trans (Finset.card_range m).le
    have pr : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    have rr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    by_cases h : T ≤ a
    · have b1 : (moments step start P T : ℝ) ≤ T := by exact_mod_cast bound T
      have b2 : (T : ℝ) ≤ a := by exact_mod_cast h
      have b0 : (0 : ℝ) ≤ moments step start P T := Nat.cast_nonneg _
      have t0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> nlinarith [mul_nonneg pr b0, mul_nonneg rr t0, mul_nonneg pr pr, mul_nonneg rr pr]
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
      have d := Nat.div_add_mod s p
      have lt := Nat.mod_lt s p0
      set j := s / p
      set m := s % p
      have e1 : a + s = a + j * p + m := by rw [← d]; ring
      rw [e1, moments_round step start P e j m, ← hr]
      have b1 : (moments step start P (a + m) : ℝ) ≤ a + m := by exact_mod_cast bound (a + m)
      have b0 : (0 : ℝ) ≤ moments step start P (a + m) := Nat.cast_nonneg _
      have m1 : (m : ℝ) ≤ p := by exact_mod_cast lt.le
      have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
      push_cast
      have : (p : ℝ) * (moments step start P (a + m) + j * r) - r * (a + j * p + m) = p * moments step start P (a + m) - r * (a + m) := by ring
      rw [this, abs_le]
      constructor <;> nlinarith [mul_nonneg pr b0, mul_nonneg rr (add_nonneg a0 m0), mul_le_mul_of_nonneg_left b1 pr,
        mul_le_mul_of_nonneg_left m1 rr, mul_le_mul_of_nonneg_left m1 pr, mul_nonneg pr a0, mul_nonneg rr a0, mul_nonneg pr pr, mul_nonneg rr pr]
  have P0 : (0 : ℝ) < p := by exact_mod_cast p0
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (tendsto_const_div_atTop_nhds_zero_nat (((p : ℝ) * (a + p) + r * (a + p)) / p))
  filter_upwards [eventually_gt_atTop 0] with T z
  have T0 : (0 : ℝ) < T := by exact_mod_cast z
  rw [Real.dist_eq, div_sub_div _ _ T0.ne' P0.ne', abs_div, abs_of_pos (mul_pos T0 P0), div_div, mul_comm (T : ℝ) p]
  refine div_le_div_of_nonneg_right ?_ (mul_pos P0 T0).le
  have := near T
  rwa [show (moments step start P T : ℝ) * p - T * r = p * moments step start P T - r * T by ring]

/-- **A finite occupant has a relative frequency for each course that it performs again and again.** `does` marks the
states in which the course is performed, and `yes` those in which the answer is yes. The relative frequency converges,
and the limit is a ratio of two whole numbers. -/
theorem it_has_a_how_often [Finite X] (does yes : X → Bool) (only : ∀ x, yes x = true → does x = true)
    (again : ∀ T, ∃ t, T ≤ t ∧ does (at_time step start t) = true) :
    ∃ y k : ℕ, 0 < k ∧ y ≤ k ∧
      Tendsto (fun T : ℕ => (moments step start yes T : ℝ) / moments step start does T) atTop (𝓝 ((y : ℝ) / k)) := by
  obtain ⟨a, p, p0, e⟩ := comes_round step start
  have mono : ∀ (P : X → Bool), Monotone (moments step start P) := fun P => monotone_nat_of_le_succ fun T => by rw [moments_succ]; omega
  have k0 : 0 < moments step start does (a + p) - moments step start does a := by
    by_contra z
    have z : moments step start does (a + p) - moments step start does a = 0 := by omega
    obtain ⟨t, ht, h⟩ := again a
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
    have h1 := moments_round step start does e (s + 1) 0
    have h2 := mono does (show a + s + 1 ≤ a + (s + 1) * p + 0 by nlinarith)
    have h3 := mono does (Nat.le_add_right a s)
    rw [moments_succ, if_pos h] at h2
    rw [z] at h1; simp at h1 h2
    omega
  refine ⟨moments step start yes (a + p) - moments step start yes a, _, k0, ?_, ?_⟩
  · -- in one period there are at most as many yes answers as performances
    have each : ∀ m, moments step start yes (a + m) - moments step start yes a ≤ moments step start does (a + m) - moments step start does a := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 := mono yes (Nat.le_add_right a m)
        have h2 := mono does (Nat.le_add_right a m)
        rw [← add_assoc, moments_succ, moments_succ]
        by_cases y : yes (at_time step start (a + m)) = true
        · rw [if_pos y, if_pos (only _ y)]; omega
        · rw [if_neg y]; split_ifs <;> omega
    exact each p
  · have P0 : (0 : ℝ) < p := by exact_mod_cast p0
    have t1 := steady step start yes p0 e
    have t2 := steady step start does p0 e
    have ne : (((moments step start does (a + p) - moments step start does a : ℕ) : ℝ) / p) ≠ 0 :=
      div_ne_zero (by exact_mod_cast k0.ne') P0.ne'
    have t := t1.div t2 ne
    rw [div_div_div_cancel_right₀ P0.ne'] at t
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    have T0 : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    exact div_div_div_cancel_right₀ T0 _ _

end round

/-! ## The smallest nonzero share -/

variable {n : ℕ}

theorem norm_two_squares (l : List State) : ∃ a b : ℤ, ‖(l.map z).sum‖ ^ 2 = 2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) ∧ |a| + |b| ≤ l.length := by
  have e : ∃ a b : ℤ, (l.map z).sum = (a : ℂ) * (1 + Complex.I) + (b : ℂ) * (-1 + Complex.I) ∧ |a| + |b| ≤ l.length := by
    induction l with
    | nil => exact ⟨0, 0, by simp, by simp⟩
    | cons s l ih =>
      obtain ⟨a, b, e, h⟩ := ih
      have l1 := abs_add_le a 1
      have l2 := abs_add_le a (-1)
      have l3 := abs_add_le b 1
      have l4 := abs_add_le b (-1)
      simp only [abs_neg, abs_one] at l1 l2 l3 l4
      rcases s with ⟨_ | _, _ | _⟩
      · exact ⟨a + -1, b, by simp only [List.map_cons, List.sum_cons, e, z]; push_cast; simp; ring, by simp only [List.length_cons]; push_cast; omega⟩
      · exact ⟨a, b + 1, by simp only [List.map_cons, List.sum_cons, e, z]; push_cast; simp; ring, by simp only [List.length_cons]; push_cast; omega⟩
      · exact ⟨a, b + -1, by simp only [List.map_cons, List.sum_cons, e, z]; push_cast; simp; ring, by simp only [List.length_cons]; push_cast; omega⟩
      · exact ⟨a + 1, b, by simp only [List.map_cons, List.sum_cons, e, z]; push_cast; simp; ring, by simp only [List.length_cons]; push_cast; omega⟩
  obtain ⟨a, b, e, h⟩ := e
  refine ⟨a, b, ?_, h⟩
  rw [e, Complex.sq_norm, Complex.normSq_apply]; simp; ring

/-- **The smallest nonzero share.** In a run with at most `L` ways, a strip whose amplitude is not zero has a Born
share of at least `1 / L²`. -/
theorem least_share (M : Moments n) (L : ℕ) (few : ∑ b, (M b).length ≤ L) (c : Fin n) (some : M.amplitude c ≠ 0) :
    1 / (L : ℝ) ^ 2 ≤ sq M c := by
  have h : M.amplitude ≠ 0 := fun z => some (congrFun z c)
  obtain ⟨a, b, e, -⟩ := norm_two_squares (M c)
  have big : 2 ≤ ‖M.amplitude c‖ ^ 2 := by
    have p : 0 < ‖M.amplitude c‖ ^ 2 := by have := norm_pos_iff.2 some; positivity
    unfold Moments.amplitude at p ⊢
    rw [e] at p ⊢
    have : (0 : ℝ) < ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by push_cast; linarith
    have : (1 : ℝ) ≤ ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by exact_mod_cast (by exact_mod_cast this : (0 : ℤ) < a ^ 2 + b ^ 2)
    push_cast at this; linarith
  have each : ∀ d, ‖M.amplitude d‖ ^ 2 ≤ 2 * ((M d).length : ℝ) ^ 2 := by
    intro d
    obtain ⟨a, b, e, h⟩ := norm_two_squares (M d)
    unfold Moments.amplitude
    rw [e]
    have : ((|a| + |b| : ℤ) : ℝ) ≤ (M d).length := by exact_mod_cast h
    push_cast at this
    have q : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ (|(a : ℝ)| + |(b : ℝ)|) ^ 2 := by
      rw [add_sq, sq_abs, sq_abs]; nlinarith [mul_nonneg (abs_nonneg (a : ℝ)) (abs_nonneg (b : ℝ))]
    have := pow_le_pow_left₀ (by positivity) this 2
    linarith
  have all : ∑ d, ‖M.amplitude d‖ ^ 2 ≤ 2 * (L : ℝ) ^ 2 := by
    calc _ ≤ ∑ d, 2 * ((M d).length : ℝ) ^ 2 := Finset.sum_le_sum fun d _ => each d
      _ = 2 * ∑ d, ((M d).length : ℝ) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ 2 * (∑ d, ((M d).length : ℝ)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun d _ => Nat.cast_nonneg _
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun d _ => Nat.cast_nonneg _) ?_ 2) (by norm_num)
          exact_mod_cast few
  have t := sum_pos h
  rw [Paper50.InMarks.sq, le_div_iff₀ t]
  by_cases z : L = 0
  · subst z; simp
  · have L0 : (0 : ℝ) < (L : ℝ) ^ 2 := by have : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero z
                                          positivity
    calc 1 / (L : ℝ) ^ 2 * ∑ b, ‖M.amplitude b‖ ^ 2 ≤ 1 / (L : ℝ) ^ 2 * (2 * (L : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left all (by positivity)
      _ = 2 := by field_simp
      _ ≤ _ := big

end Paper50.InMarks
end

open Paper50.InMarks in
#print axioms one_third_and_one_fifth
open Paper50.InMarks in
#print axioms it_has_a_how_often
open Paper50.InMarks in
#print axioms least_share
