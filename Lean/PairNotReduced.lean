/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import PairOfAnswers

/- A four-list separation that also excludes approximation. -/
open Complex
namespace Minimal.Stages.Own.PairGap

def x : Runs 2 := ![[(true,true)],[]]
def y : Runs 2 := ![[],[(true,true)]]
def z : Runs 2 := ![[(true,true)],[(true,true),(true,true)]]

theorem bx : NotAll x := ⟨0, by simpa [x,comesTo,Simple.val] using one_I⟩
theorem byy : NotAll y := ⟨1, by simpa [y,comesTo,Simple.val] using one_I⟩
theorem bz : NotAll z := ⟨0, by simpa [z,comesTo,Simple.val] using one_I⟩

/-- the four products, for the first strip and the first output: 1/2, 0, 1/2 and 9/50 -/
theorem targets : joint x 0 true = 1/2 ∧ joint y 0 true = 0 ∧
    joint onceEach 0 true = 1/2 ∧ joint z 0 true = 9/50 := by
  refine ⟨?_,?_,distinguish.1,?_⟩ <;>
    simp only [joint,first_rate bx,first_rate byy,first_rate bz,second_rate bx,
      second_rate byy,second_rate bz,mirror_yes,Fin.sum_univ_two] <;>
    norm_num [amp,x,y,z,comesTo,Simple.val,normSq_apply]

variable {m : ℕ} {q : Runs (2+m) → Fin (2+m) → ℝ} {O : Type} [DecidableEq O] [Fintype O]

theorem four_lists (h : NoTrace q) (four : 4 ≤ 2+m) (A : Asking 2 m O) (o : O) :
    5 * A.share q z o + A.share q x o = 4 * A.share q onceEach o + 2 * A.share q y o := by
  have u : amp x + amp y = amp onceEach := by
    funext i; fin_cases i <;> simp [amp,x,y,onceEach,comesTo]
  have v : amp x + amp y + amp y = amp z := by
    funext i; fin_cases i <;> simp [amp,x,y,z,comesTo]
  have r := A.it_goes_in_pairs (amp x) (amp y) (amp y) o
  have d : A.weight (amp y + amp y) o = 4 * A.weight (amp y) o := by
    rw [← two_smul ℂ (amp y)]
    simp only [Asking.weight,spread_smul,sums_smul,normSq_mul,← Finset.mul_sum]
    norm_num [normSq_apply]
  rw [v,u,d] at r
  obtain ⟨N,N0,S⟩ := A.in_all
  have p : (0:ℝ) < N := by exact_mod_cast N0
  have share : ∀ {w : Runs 2}, NotAll w → A.share q w o * (N * ∑ i, normSq (amp w i)) = A.weight (amp w) o := by
    intro w hw
    have pos := mul_pos p (size_pos hw)
    obtain ⟨a,ha⟩ := hw
    rw [h.how_often four A w ha,S w]
    exact div_mul_cancel₀ _ pos.ne'
  have e1 := share bx
  have e2 := share byy
  have e3 := share bright
  have e4 := share bz
  have s1 : ∑ i, normSq (amp x i) = 2 := by norm_num [Fin.sum_univ_two,amp,x,comesTo,Simple.val,normSq_apply]
  have s2 : ∑ i, normSq (amp y i) = 2 := by norm_num [Fin.sum_univ_two,amp,y,comesTo,Simple.val,normSq_apply]
  have s3 : ∑ i, normSq (amp onceEach i) = 4 := by norm_num [Fin.sum_univ_two,amp,onceEach,comesTo,Simple.val,normSq_apply]
  have s4 : ∑ i, normSq (amp z i) = 10 := by norm_num [Fin.sum_univ_two,amp,z,comesTo,Simple.val,normSq_apply]
  rw [s1] at e1; rw [s2] at e2; rw [s3] at e3; rw [s4] at e4
  apply mul_right_cancel₀ p.ne'
  linear_combination (r + e4 + e1 - 2 * e3 - 2 * e2) / 2

theorem uniform_floor (h : NoTrace q) (four : 4 ≤ 2+m) (A : Asking 2 m O) (o : O) :
    ∃ w ∈ [x,y,onceEach,z], (1:ℝ)/20 ≤ |A.share q w o - joint w 0 true| := by
  by_contra! H
  obtain ⟨a,b,c,d⟩ := targets
  have s := abs_lt.mp (H x (by simp))
  have t := abs_lt.mp (H y (by simp))
  have u := abs_lt.mp (H onceEach (by simp))
  have v := abs_lt.mp (H z (by simp))
  rw [a] at s; rw [b] at t; rw [c] at u; rw [d] at v
  linarith only [four_lists h four A o,s.2,t.1,u.1,v.2]

#print axioms targets
#print axioms four_lists
#print axioms uniform_floor
end Minimal.Stages.Own.PairGap
