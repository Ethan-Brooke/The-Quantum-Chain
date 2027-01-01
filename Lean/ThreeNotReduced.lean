/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import ThreeStrips
import WhatAYesLeaves

/- The three-strip rule cannot be the result of any one fixed question of
   the squared amplitudes on four or more positions. One initial reading throughout. -/
open Complex
namespace Minimal.Stages.Own.ThreeGap
open Plain Simple

def start : Reading 3 := ![(true,false),(true,false),(true,false)]
def x : Runs 3 := ![[],[(true,true)],[]]
def y : Runs 3 := ![[(true,true)],[],[]]
def u : Runs 3 := ![[(true,true)],[(true,true)],[]]
def z : Runs 3 := ![[(true,true),(true,false),(true,true),(false,true)],[(true,true)],[]]

theorem four_runs [Movers] {c : Fin (Movers.many 3)} (hc : Movers.mv 3 c = Equiv.swap 0 1) :
    atStrips (seen [.inl 1] start) = x ∧
    atStrips (seen [.inl 0] start) = y ∧
    atStrips (seen [.inl 0,.inl 1] start) = u ∧
    atStrips (seen [.inl 0,.inr c,.inl 0,.inl 0] start) = z := by
  have f : List.finRange 3 = [0, 1, 2] := rfl
  have h0 : Met (0 : Fin 3) (.inr c : Step 3 (Movers.many 3)) := by simp [Met,hc]
  have h1 : Met (1 : Fin 3) (.inr c : Step 3 (Movers.many 3)) := by simp [Met,hc]
  have h2 : ¬ Met (2 : Fin 3) (.inr c : Step 3 (Movers.many 3)) := by simp [Met,hc,Equiv.swap_apply_def]
  have E : ∀ a b : Fin 3, Met a (.inl b : Step 3 (Movers.many 3)) ↔ a = b := by intros; rfl
  simp only [seen,f,List.filter_cons,decide_eq_true_eq,h0,h1,h2,E,Simple.step,hc]
  refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;> rfl

theorem bx : NotAll x := ⟨1, by simpa [x,comesTo,Simple.val] using one_I⟩
theorem byy : NotAll y := ⟨0, by simpa [y,comesTo,Simple.val] using one_I⟩
theorem bu : NotAll u := ⟨0, by simpa [u,comesTo,Simple.val] using one_I⟩
theorem bz : NotAll z := ⟨1, by simpa [z,comesTo,Simple.val] using one_I⟩

/-- the four shares of the first strip by the rule for three strips: 0, 1, 1/2 and 0 -/
theorem targets : other x 0 = 0 ∧ other y 0 = 1 ∧ other u 0 = 1/2 ∧ other z 0 = 0 := by
  have h := three_are_not_enough
  refine ⟨h.nothing _ _ rfl,?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := byy
    have p := other_one y i hi
    rwa [Fin.sum_univ_three,h.nothing y 1 rfl,h.nothing y 2 rfl,add_zero,add_zero] at p
  · obtain ⟨i,hi⟩ := bu
    have p := other_one u i hi
    have E : other u 1 = other u 0 := rfl
    rw [Fin.sum_univ_three,h.nothing u 2 rfl,E] at p
    linarith
  · have E : other z = other ![[(true,true),(true,true)],[(true,true)],[]] := by
      apply h.only_the_sums
      · intro i; fin_cases i <;> simp [z,comesTo,Simple.val]; ring
      · intro i; fin_cases i <;> simp [z]
    rw [E,once_and_twice.1]; rfl

variable {m : ℕ} {q : Runs (3+m) → Fin (3+m) → ℝ} {O : Type} [DecidableEq O] [Fintype O]

theorem four_lists (h : NoTrace q) (four : 4 ≤ 3+m) (A : Asking 3 m O) (o : O) :
    5 * A.share q z o + A.share q x o = 4 * A.share q u o + 2 * A.share q y o := by
  have hu : amp x + amp y = amp u := by
    funext i; fin_cases i <;> simp [amp,x,y,u,comesTo]
  have v : amp x + amp y + amp y = amp z := by
    funext i; fin_cases i <;> simp [amp,x,y,z,comesTo,Simple.val] <;> ring
  have r := A.it_goes_in_pairs (amp x) (amp y) (amp y) o
  have d : A.weight (amp y + amp y) o = 4 * A.weight (amp y) o := by
    rw [← two_smul ℂ (amp y)]
    simp only [Asking.weight,spread_smul,sums_smul,normSq_mul,← Finset.mul_sum]
    norm_num [normSq_apply]
  rw [v,hu,d] at r
  obtain ⟨N,N0,S⟩ := A.in_all
  have p : (0:ℝ) < N := by exact_mod_cast N0
  have share : ∀ {w : Runs 3}, NotAll w → A.share q w o * (N * ∑ i, normSq (amp w i)) = A.weight (amp w) o := by
    intro w hw
    have pos := mul_pos p (size_pos hw)
    obtain ⟨a,ha⟩ := hw
    rw [h.how_often four A w ha,S w]
    exact div_mul_cancel₀ _ pos.ne'
  have e1 := share bx
  have e2 := share byy
  have e3 := share bu
  have e4 := share bz
  have s1 : ∑ i, normSq (amp x i) = 2 := by
    rw [Fin.sum_univ_three, show amp x 2 = 0 by rfl]
    norm_num [amp,x,comesTo,Simple.val,normSq_apply]
  have s2 : ∑ i, normSq (amp y i) = 2 := by
    rw [Fin.sum_univ_three, show amp y 2 = 0 by rfl]
    norm_num [amp,y,comesTo,Simple.val,normSq_apply]
  have s3 : ∑ i, normSq (amp u i) = 4 := by
    rw [Fin.sum_univ_three, show amp u 2 = 0 by rfl]
    norm_num [amp,u,comesTo,Simple.val,normSq_apply]
  have s4 : ∑ i, normSq (amp z i) = 10 := by
    rw [Fin.sum_univ_three, show amp z 2 = 0 by rfl]
    norm_num [amp,z,comesTo,Simple.val,normSq_apply]
  rw [s1] at e1; rw [s2] at e2; rw [s3] at e3; rw [s4] at e4
  apply mul_right_cancel₀ p.ne'
  linear_combination (r + e4 + e1 - 2 * e3 - 2 * e2) / 2

theorem uniform_floor (h : NoTrace q) (four : 4 ≤ 3+m) (A : Asking 3 m O) (o : O) :
    ∃ w ∈ [x,y,u,z], (1:ℝ)/3 ≤ |A.share q w o - other w 0| := by
  by_contra! H
  obtain ⟨a,b,c,d⟩ := targets
  have s := abs_lt.mp (H x (by simp))
  have t := abs_lt.mp (H y (by simp))
  have ui := abs_lt.mp (H u (by simp))
  have v := abs_lt.mp (H z (by simp))
  rw [a] at s; rw [b] at t; rw [c] at ui; rw [d] at v
  linarith only [four_lists h four A o,s.2,t.1,ui.1,v.2]

#print axioms four_runs
#print axioms targets
#print axioms four_lists
#print axioms uniform_floor
end Minimal.Stages.Own.ThreeGap
