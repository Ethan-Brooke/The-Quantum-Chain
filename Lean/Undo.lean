/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Outside
open Matrix Complex

/-!
**What it would take to derive superposition: the step that can be proved.**
Two strips are left alone or exchanged, and no record says which. The sentence that is used: a process that keeps no record erases nothing held.
Here a choice is a 2 by 2 table: how much goes from each start to each end. To erase nothing held is that some one table brings everything home.
-/
namespace Undo
set_option autoImplicit false

/-- the exchange -/
def X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- **A coin toss erases.** Take a choice with plain chances, both ends open from each start. No table of plain chances brings everything home -/
theorem a_coin_toss_erases (M N : Matrix (Fin 2) (Fin 2) ℝ) (open_ : ∀ a b, 0 < M a b) (plain : ∀ a b, 0 ≤ N a b) : N * M ≠ 1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1; have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01 h00
  have a := mul_nonneg (plain 0 0) (open_ 0 1).le; have b := mul_nonneg (plain 0 1) (open_ 1 1).le
  have z0 : N 0 0 = 0 := by rcases mul_eq_zero.1 (by linarith : N 0 0 * M 0 1 = 0) with h | h; exact h; exact absurd h (open_ 0 1).ne'
  have z1 : N 0 1 = 0 := by rcases mul_eq_zero.1 (by linarith : N 0 1 * M 1 1 = 0) with h | h; exact h; exact absurd h (open_ 1 1).ne'
  rw [z0, z1] at h00; norm_num at h00

/-- the plain half and half, whatever it is followed by, forgets which of the two it began from -/
theorem half_and_half_forgets (p : Fin 2 → ℝ) : (!![1/2, 1/2; 1/2, 1/2] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ p = (!![1/2, 1/2; 1/2, 1/2] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![p 1, p 0] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- **To come home, two ways must cancel.** Any numbers at all: if both ends are open from each start and something brings everything home, then two of the ways there and back are not nothing, and come to nothing together -/
theorem two_ways_must_cancel {K : Type} [Field K] (M N : Matrix (Fin 2) (Fin 2) K) (open_ : ∀ a b, M a b ≠ 0) (home : N * M = 1) :
    N 0 0 * M 0 1 ≠ 0 ∧ N 0 1 * M 1 1 ≠ 0 ∧ N 0 0 * M 0 1 + N 0 1 * M 1 1 = 0 := by
  have h01 := congrFun (congrFun home 0) 1; have h00 := congrFun (congrFun home 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01 h00
  have n0 : N 0 0 ≠ 0 := by
    intro z; rw [z, zero_mul, zero_add] at h01
    rcases mul_eq_zero.1 h01 with h | h
    · rw [z, h] at h00; simp at h00
    · exact open_ 1 1 h
  have n1 : N 0 1 ≠ 0 := by
    intro z; rw [z, zero_mul, add_zero] at h01
    rcases mul_eq_zero.1 h01 with h | h
    · exact n0 h
    · exact open_ 0 1 h
  exact ⟨mul_ne_zero n0 (open_ 0 1), mul_ne_zero n1 (open_ 1 1), h01⟩

/-- **On the strips, a quarter turn does it, and only that.** Left alone, or exchanged and stepped `k` times, the two added: something brings everything home exactly when `k` is odd -/
theorem only_a_quarter_turn (k : ℕ) : (∃ N : Matrix (Fin 2) (Fin 2) ℂ, N * (1 + I ^ k • X) = 1) ↔ Odd k := by
  have d : (1 + I ^ k • X).det = 1 - (I ^ k) ^ 2 := by simp [X, Matrix.det_fin_two, sq]
  have e : (I ^ k) ^ 2 = (-1 : ℂ) ^ k := by rw [← pow_mul, mul_comm, pow_mul, I_sq]
  constructor
  · rintro ⟨N, h⟩
    by_contra c
    have ev : Even k := by simpa using c
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, d, e, ev.neg_one_pow] at this; simp at this
  · intro o
    refine ⟨(1 + I ^ k • X)⁻¹, Matrix.nonsing_inv_mul _ ?_⟩
    rw [d, e, o.neg_one_pow]; norm_num

/-- and what brings it home is of the same kind: left alone, or exchanged and stepped three times. The four ways there and back: two add, two cancel -/
theorem there_and_back : (1 + I ^ 3 • X) * (1 + I ^ 1 • X) = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  ext i j; fin_cases i <;> fin_cases j <;> simp [X, h3, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [I_sq] <;> norm_num

/-- twice the same way: the exchange for certain, though once is open both ways -/
theorem twice_is_the_exchange : (1 + I • X) * (1 + I • X) = (2 * I) • X := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [I_sq] <;> norm_num

end Undo
#print axioms Undo.a_coin_toss_erases
#print axioms Undo.half_and_half_forgets
#print axioms Undo.two_ways_must_cancel
#print axioms Undo.only_a_quarter_turn
#print axioms Undo.there_and_back
#print axioms Undo.twice_is_the_exchange
