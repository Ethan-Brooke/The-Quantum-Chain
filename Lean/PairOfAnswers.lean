/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import WhatAYesLeaves

/- The two questions have valid individual shares. Their product is an
   abstract table on the same input, without any implementation claim. -/
open Complex
namespace Minimal.Stages.Own.PairGap

noncomputable def first (x : Runs 2) (g : Fin 2) := alone (m := 2) shares id x g
noncomputable def second (x : Runs 2) (t : Bool) := mirrorOfTwo.share shares x t
noncomputable def joint (x : Runs 2) (g : Fin 2) (t : Bool) := first x g * second x t

theorem first_rate {x : Runs 2} (hx : NotAll x) (g : Fin 2) :
    first x g = normSq (amp x g) / ∑ a, normSq (amp x a) := by
  rw [first,alone_is the_squares_keep_them (by decide) _ hx]
  fin_cases g <;> simp [Fin.sum_univ_two, onlyAt]

theorem second_rate {x : Runs 2} (hx : NotAll x) (t : Bool) :
    second x t = mirrorOfTwo.weight (amp x) t / (2 * ∑ a, normSq (amp x a)) := by
  obtain ⟨a,ha⟩ := hx
  rw [second,the_squares_keep_them.how_often (by decide) mirrorOfTwo x ha]
  change mirrorOfTwo.weight (amp x) t / (∑ o, mirrorOfTwo.weight (amp x) o) = _
  rw [mirror_in_all]

/-- the products, summed over the second answer, are how often the first comes by itself -/
theorem stays {x : Runs 2} (hx : NotAll x) (g : Fin 2) :
    ∑ t, joint x g t = first x g := by
  simp only [joint,second_rate hx,← Finset.mul_sum,← Finset.sum_div,mirror_in_all]
  rw [div_self (mul_pos (by norm_num) (size_pos hx)).ne',mul_one]

theorem is_distribution {x : Runs 2} (hx : NotAll x) :
    (∀ g t, 0 ≤ joint x g t) ∧ ∑ g, ∑ t, joint x g t = 1 := by
  constructor
  · intro g t
    rw [joint,first_rate hx,second_rate hx]
    exact mul_nonneg (div_nonneg (normSq_nonneg _) (size_pos hx).le)
      (div_nonneg (mirrorOfTwo.weight_nonneg _ _) (mul_pos (by norm_num) (size_pos hx)).le)
  · simp only [stays hx,first_rate hx,← Finset.sum_div]
    exact div_self (size_pos hx).ne'

/-- where the first answer is sure, the product is how often the second comes by itself -/
theorem sure {x : Runs 2} {g : Fin 2} (h : first x g = 1) (t : Bool) :
    joint x g t = second x t := by rw [joint,h,one_mul]

theorem on_group {x : Runs 2} (hx : NotAll x) (g : Fin 2)
    (onG : ∀ a, id a ≠ g → x a = []) (t : Bool) : joint x g t = second x t := by
  apply sure
  rw [first_rate hx]
  have e : ∀ a, normSq (amp x a) = if a = g then normSq (amp x g) else 0 := by
    intro a
    by_cases ha : a = g
    · simp [ha]
    · simp [ha,amp,onG a ha,comesTo]
  have z : (∑ a, normSq (amp x a)) = normSq (amp x g) := by
    rw [Finset.sum_congr rfl (fun i _ => e i)]
    simp
  exact (div_eq_iff (size_pos hx).ne').2 (by rw [one_mul,z])

theorem bright : NotAll onceEach := by
  refine ⟨0, ?_⟩
  simpa [onceEach,comesTo,Simple.val] using one_I

theorem distinguish :
    joint onceEach 0 true = 1/2 ∧
    first onceEach 0 * second (kept id 0 onceEach) true = 1/4 := by
  have k : NotAll (kept id 0 onceEach) := by
    refine ⟨0, ?_⟩
    simpa [kept,onceEach,comesTo,Simple.val] using one_I
  simp only [joint,first_rate bright,second_rate bright,second_rate k,mirror_yes,Fin.sum_univ_two]
  norm_num [amp,onceEach,kept,comesTo,Simple.val,normSq_apply]

/-- No fixed raw reduction of this ordered table, for any number of spares
    giving at least four output positions. -/
theorem no_fixed_pair {m : ℕ} {q : Runs (2+m) → Fin (2+m) → ℝ}
    (h : NoTrace q) (four : 4 ≤ 2+m) (A : Asking 2 m (Fin 2 × Bool)) :
    ¬ (∀ x, NotAll x → ∀ g t, A.share q x (g,t) = joint x g t) := by
  intro eq
  have f : ∀ x, NotAll x → ∀ g, alone q id x g = first x g := by
    intro x hx g
    rw [first,alone_is h four _ hx,alone_is the_squares_keep_them (by decide) _ hx]
  have i : InTurn q shares id A mirrorOfTwo := by
    constructor
    · intro x hx g
      simp only [eq x hx,stays hx,f x hx]
    · intro x g hx onG t
      rw [eq x hx]
      exact on_group hx g onG t
  have k := what_a_yes_leaves h four i bright 0 true
  rw [eq _ bright,f _ bright,distinguish.1] at k
  have bad : (1:ℝ)/2 = 1/4 := k.trans distinguish.2
  norm_num at bad

#print axioms is_distribution
#print axioms stays
#print axioms sure
#print axioms on_group
#print axioms distinguish
#print axioms no_fixed_pair
end Minimal.Stages.Own.PairGap
