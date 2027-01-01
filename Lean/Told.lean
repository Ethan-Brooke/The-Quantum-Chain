/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import WayRound

/-!
**The model meets the second road's conditions, and what two are told by.**

The second half is known: it is local tomography, which real quantum theory lacks and complex quantum theory has (Hardy and Wootters 2012, and before them Araki 1980 and Wootters). It is here to be used.
-/

set_option autoImplicit false

open Matrix Complex
open scoped Kronecker

namespace Forcing

open Minimal.Stages (Reading Run)

variable [Minimal.Stages.Movers]

/-- **the model has a way round,** and any mark of it can be changed with all but one other left alone -/
theorem the_model_goes_round {n : ℕ} (hn : 0 < n) : WayRound (model n) ∧ HereAlone (model n) := by
  constructor
  · let B : Fin n × Bool → Fin n × Bool → ℝ := fun p q => if p.1 = q.1 then (if p.2 = q.2 then 0 else if p.2 then -1 else 1) else 0
    refine ⟨B, ?_, ⟨(⟨0, hn⟩, false), (⟨0, hn⟩, true), by simp [B]⟩, ?_⟩
    · rintro ⟨a, b⟩ ⟨a', b'⟩
      by_cases e : a = a'
      · subst e; cases b <;> cases b' <;> simp [B]
      · simp [B, e, Ne.symm e]
    · have t : ∀ o o' : Fin n × Bool → Bool, table B o o' = ∑ a, (sg (o (a, false)) * sg (o' (a, true)) - sg (o (a, true)) * sg (o' (a, false))) := fun o o' => by
        rw [table, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Fintype.sum_bool, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a (fun b _ hb => by simp [B, Ne.symm hb]) (by simp), Finset.sum_eq_single a (fun b _ hb => by simp [B, Ne.symm hb]) (by simp)]
        simp [B]; ring
      have neg : ∀ b, sg (!b) = - sg b := fun b => by cases b <;> simp [sg]
      have key : ∀ s (x y : Reading n), table B (marks (Simple.step (Minimal.Stages.Movers.mv n) s x)) (marks (Simple.step (Minimal.Stages.Movers.mv n) s y)) = table B (marks x) (marks y) := fun s x y => by
        rw [t, t]
        rcases s with r | j
        · refine Finset.sum_congr rfl fun a _ => ?_
          by_cases e : a = r
          · simp only [marks, Simple.step, Simple.turn, e, if_true, Bool.false_eq_true, if_false, neg]; ring
          · simp [marks, Simple.step, e]
        · rw [← Equiv.sum_comp (Minimal.Stages.Movers.mv n j) fun a => sg (marks x (a, false)) * sg (marks y (a, true)) - sg (marks x (a, true)) * sg (marks y (a, false))]
          exact Finset.sum_congr rfl fun a _ => by simp [marks, Simple.step]
      exact key
  · rintro ⟨r, b⟩
    refine ⟨([.inl r] : Run n), (r, !b), ⟨(fun _ => (!b, true) : Reading n), ?_⟩, ?_⟩
    · change marks (Simple.step (Minimal.Stages.Movers.mv n) (.inl r) fun _ => (!b, true)) (r, b) ≠ marks (fun _ => (!b, true)) (r, b)
      cases b <;> simp [marks, Simple.step, Simple.turn]
    · have : ∀ (x : Reading n) (i : Fin n × Bool), i ≠ (r, b) → i ≠ (r, !b) → marks (Simple.step (Minimal.Stages.Movers.mv n) (.inl r) x) i = marks x i := by
        rintro x ⟨a, d⟩ h1 h2
        have : a ≠ r := by rintro rfl; cases b <;> cases d <;> simp at h1 h2
        simp [marks, Simple.step, this]
      exact this

omit [Minimal.Stages.Movers] in
/-- **With real numbers, two together can hold what isn't told by asking each.** For things of two marks or more there is a symmetric matrix of the pair, not nought, that every question of the one with every question of the other scores at nought -/
theorem real_numbers_miss {m n : ℕ} : ∃ X : Matrix (Fin (m + 2) × Fin (n + 2)) (Fin (m + 2) × Fin (n + 2)) ℝ, Xᵀ = X ∧ X ≠ 0 ∧
    ∀ (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ), Aᵀ = A → Bᵀ = B → ((A ⊗ₖ B) * X).trace = 0 := by
  let K : ∀ k : ℕ, Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := fun k => Matrix.single 0 1 1 - Matrix.single 1 0 1
  have anti : ∀ k, (K k)ᵀ = - K k := fun k => by simp [K]
  have z : ∀ k (A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ), Aᵀ = A → (A * K k).trace = 0 := fun k A hA => by
    have : (A * K k).trace = - (A * K k).trace := by
      conv_lhs => rw [← Matrix.trace_transpose, Matrix.transpose_mul, anti, hA, Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm]
    linarith
  refine ⟨K m ⊗ₖ K n, ?_, fun h => ?_, fun A B hA hB => ?_⟩
  · rw [← Matrix.kroneckerMap_transpose, anti, anti]; ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply]
  · have := congrFun (congrFun h (0, 0)) (1, 1)
    simp [K, Matrix.kroneckerMap_apply] at this
  · rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, z m A hA, zero_mul]

omit [Minimal.Stages.Movers] in
/-- **With complex numbers, nothing is missed.** A Hermitian matrix of the pair that every question of the one with every question of the other scores at nought is nought -/
theorem complex_numbers_miss_nothing {m n : ℕ} (X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
    (h : ∀ (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ), Aᴴ = A → Bᴴ = B → ((A ⊗ₖ B) * X).trace = 0) : X = 0 := by
  -- any matrix is two Hermitian ones
  have split : ∀ {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ), ∃ H H' : Matrix (Fin k) (Fin k) ℂ, Hᴴ = H ∧ H'ᴴ = H' ∧ A = H + I • H' := fun A =>
    ⟨(1 / 2 : ℂ) • (A + Aᴴ), (-I / 2) • (A - Aᴴ), by simp [conjTranspose_smul, add_comm], by
      rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, ← neg_sub A, smul_neg, ← neg_smul]; congr 1; simp [neg_div], by
      rw [smul_smul, show I * (-I / 2) = 1 / 2 by rw [mul_div_assoc', mul_neg, I_mul_I, neg_neg], ← smul_add, show A + Aᴴ + (A - Aᴴ) = (2 : ℂ) • A by rw [two_smul]; abel, smul_smul]; norm_num⟩
  have all : ∀ (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ), ((A ⊗ₖ B) * X).trace = 0 := fun A B => by
    obtain ⟨H, H', h1, h2, rfl⟩ := split A; obtain ⟨J, J', j1, j2, rfl⟩ := split B
    simp only [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, h _ _ h1 j1, h _ _ h1 j2, h _ _ h2 j1, h _ _ h2 j2]
    simp
  ext ⟨a, b⟩ ⟨c, d⟩
  have := all (Matrix.single c a 1) (Matrix.single d b 1)
  rw [show (Matrix.single c a (1 : ℂ)) ⊗ₖ (Matrix.single d b (1 : ℂ)) = Matrix.single (c, d) (a, b) 1 by
    ext ⟨x, y⟩ ⟨u, v⟩; simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, Prod.mk.injEq]; split_ifs <;> simp_all] at this
  simpa [Matrix.trace_single_mul] using this

end Forcing
#print axioms Forcing.the_model_goes_round
#print axioms Forcing.real_numbers_miss
#print axioms Forcing.complex_numbers_miss_nothing
