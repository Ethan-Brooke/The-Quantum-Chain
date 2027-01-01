/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Meetings

/-!
**A closed run of an occupant never tells more than quantum theory lets it.**
1. In a closed run the steps that a strip makes by itself can be reckoned out. What is left is one term for each exchange, and the term is the square root of the exchange: half an exchange.
2. That is a table that keeps lengths. So the two numbers of an occupant after a closed run with `m` exchanges have squares that come to no more than `4 m²`, and so to no more than four times the moments of the one times the moments of the other.
3. So a device that meets each of the two strips once finds just what a test of quantum theory finds, or else as good as tosses a coin.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own
open Simple (turn val Step)
variable [Movers]

/-- how many operations of the run something happens to the strip in: its own moments -/
def times {n : ℕ} (a : Fin n) (w : Run n) : ℕ := w.countP fun s => Met a s
/-- the operations that change the two strips about -/
def Changes (s : Step 2 (Movers.many 2)) : Prop := ∃ c, s = .inr c ∧ Movers.mv 2 c ≠ 1
/-- how many they are -/
def exchanges (w : Run 2) : ℕ := w.countP fun s => match s with | .inl _ => false | .inr c => Movers.mv 2 c ≠ 1

/-- the part of the way that the strips' own steps make -/
noncomputable def κ : ℂ := (1 - I) / 2
/-- **half an exchange:** done twice it is the exchange -/
noncomputable def halfway (v : Fin 2 → ℂ) : Fin 2 → ℂ := ![κ * v 0 + (1 - κ) * v 1, (1 - κ) * v 0 + κ * v 1]

theorem halfway_twice (v : Fin 2 → ℂ) : halfway (halfway v) = ![v 1, v 0] := by
  have h : κ * κ + (1 - κ) * (1 - κ) = 0 := by unfold κ; ring_nf; simp
  have k : κ * (1 - κ) + (1 - κ) * κ = 1 := by unfold κ; ring_nf; simp; norm_num
  funext a; fin_cases a
  · simp [halfway]; linear_combination v 0 * h + v 1 * k
  · simp [halfway]; linear_combination v 1 * h + v 0 * k

/-- the length of the two numbers, squared -/
noncomputable def size (v : Fin 2 → ℂ) : ℝ := normSq (v 0) + normSq (v 1)

theorem halfway_size (v : Fin 2 → ℂ) : size (halfway v) = size v := by
  simp only [size, halfway, κ, cons_val_zero, cons_val_one, normSq_apply]
  simp; ring

/-- what each exchange leaves, added up over the run -/
noncomputable def halves : Run 2 → (Fin 2 → ℂ) → (Fin 2 → ℂ)
  | [], _ => 0
  | .inl b :: u, v => halves u (act (.inl b) v)
  | .inr c :: u, v => (if Movers.mv 2 c = 1 then 0 else halfway v) + halves u (act (.inr c) v)

theorem two_ways (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by revert σ; decide

/-- **1. The steps can be reckoned out:** the moments of a run add up to what its exchanges leave, and a part of the way from the start to the end -/
theorem reckoned_out (w : Run 2) (v : Fin 2 → ℂ) : own w v = halves w v + κ • (go w v - v) := by
  induction w generalizing v with
  | nil => simp [own, halves, go]
  | cons s u ih =>
    rw [own, ih, show go (s :: u) v = go u (act s v) from rfl]
    have k : κ * (I - 1) = I := by unfold κ; linear_combination (-1 / 2 : ℂ) * I_sq
    rcases s with b | c
    · rw [halves]; funext a
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Met, act]
      split_ifs
      · linear_combination (-v a) * k
      · ring
    · rw [halves]; funext a
      rcases two_ways (Movers.mv 2 c) with h | h
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Met, act, h]; simp
      · have n1 : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Met, act, h, n1, if_false]
        fin_cases a <;> simp [halfway] <;> ring

theorem act_size (s : Step 2 (Movers.many 2)) (v : Fin 2 → ℂ) : size (act s v) = size v := by
  rcases s with b | c
  · simp only [size, act]; split_ifs <;> simp [normSq_mul]
  · rcases two_ways (Movers.mv 2 c) with h | h
    · simp [size, act, h]
    · simp [size, act, h, add_comm]

/-- lengths add up to no less than the length of the sum -/
theorem size_add (u v : Fin 2 → ℂ) : Real.sqrt (size (u + v)) ≤ Real.sqrt (size u) + Real.sqrt (size v) := by
  have e : ∀ w : Fin 2 → ℂ, Real.sqrt (size w) = ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin 2))‖ := fun w => by
    rw [EuclideanSpace.norm_eq]; congr 1; simp [size, normSq_eq_norm_sq]
  rw [e, e, e, WithLp.toLp_add]; exact norm_add_le _ _

theorem halves_size (w : Run 2) (v : Fin 2 → ℂ) : Real.sqrt (size (halves w v)) ≤ exchanges w * Real.sqrt (size v) := by
  induction w generalizing v with
  | nil => simp [halves, exchanges, size]
  | cons s u ih =>
    rcases s with b | c
    · have := ih (act (.inl b) v); rw [act_size] at this
      rw [halves, exchanges, List.countP_cons]; simpa [exchanges] using this
    · have := ih (act (.inr c) v); rw [act_size] at this
      rw [halves, exchanges, List.countP_cons]
      by_cases h : Movers.mv 2 c = 1
      · simpa [h, exchanges] using this
      · have t := size_add (halfway v) (halves u (act (.inr c) v)); rw [halfway_size] at t
        simp only [h, if_false, ne_eq, not_false_eq_true, decide_true, if_true]
        push_cast; rw [exchanges] at this; linarith

/-- **2. A closed run of an occupant is no longer than its exchanges** -/
theorem closed_size (w : Run 2) (h : mat1 w = 1) (v : Fin 2 → ℂ) : size (own w v) ≤ (exchanges w : ℝ) ^ 2 * size v := by
  have e : own w v = halves w v := by rw [reckoned_out, home h]; simp
  have s0 : ∀ v : Fin 2 → ℂ, 0 ≤ size v := fun v => add_nonneg (normSq_nonneg _) (normSq_nonneg _)
  have b := halves_size w v
  rw [e, ← Real.sq_sqrt (s0 (halves w v)), ← Real.sq_sqrt (s0 v), ← mul_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) b 2

theorem exchanges_le (a : Fin 2) (w : Run 2) : exchanges w ≤ times a w := by
  refine List.countP_mono_left fun s _ h => ?_
  rcases s with b | c
  · simp at h
  · simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at h
    rcases two_ways (Movers.mv 2 c) with q | q
    · exact absurd q h
    · simp only [Met, q, decide_eq_true_eq]; revert a; decide

/-- and so than four times the moments of the one strip times those of the other -/
theorem occupant_bound (w : Run 2) (h : mat1 w = 1) (x : Reading 2) : size (own w (vec x)) ≤ 4 * times 0 w * times 1 w := by
  have b := closed_size w h (vec x)
  have s : size (vec x) = 4 := by
    have : ∀ p : Bool × Bool, normSq (val p) = 2 := by rintro ⟨a, b⟩; cases a <;> cases b <;> simp [val, normSq_apply] <;> norm_num
    simp only [size, vec, this]; norm_num
  rw [s] at b
  have p : (exchanges w : ℝ) ≤ times 0 w := by exact_mod_cast exchanges_le 0 w
  have q : (exchanges w : ℝ) ≤ times 1 w := by exact_mod_cast exchanges_le 1 w
  have e0 : (0 : ℝ) ≤ exchanges w := Nat.cast_nonneg _
  nlinarith [mul_le_mul p q e0 (e0.trans p)]

/-- **3. A test of quantum theory, or a coin.** Of the cases in which a device meets each of two strips once, let the part in which it finds them alike be as `one_meeting_each` has it. Then it is `l` times what quantum theory gives for the test "both the same way", and `1 - l` times one half, with `l` between nothing and one -/
theorem a_test_or_a_coin (u v : ℂ) (L M : ℝ) (hL : 0 < L) (hM : 0 < M) (b : normSq u + normSq v ≤ 4 * L * M) (n0 : 0 < normSq u + normSq v) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ (2 * L * M + (star u * v).re) / (4 * L * M) = l * (normSq (u + v) / (2 * (normSq u + normSq v))) + (1 - l) * (1 / 2) := by
  refine ⟨(normSq u + normSq v) / (4 * L * M), by positivity, by rw [div_le_one (by positivity)]; exact b, ?_⟩
  have e : normSq (u + v) = normSq u + normSq v + 2 * (star u * v).re := by rw [normSq_add]; simp
  rw [e]; field_simp; ring

end Minimal.Stages.Own
#print axioms Minimal.Stages.Own.halfway_twice
#print axioms Minimal.Stages.Own.reckoned_out
#print axioms Minimal.Stages.Own.closed_size
#print axioms Minimal.Stages.Own.occupant_bound
#print axioms Minimal.Stages.Own.a_test_or_a_coin
