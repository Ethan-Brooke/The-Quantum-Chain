/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import AFixedLoss

/-!
**What a trace would look like, for the article.**
`AFixedLoss` shows that a pulse which carries a system from one strip to the other leaves a wrong share of at least `(1 - u) / 2`, if each of its steps leaves at least as many moments as it carries across. Here are the two cases that the article names.
1. A half-silvered mirror passed twice in the same sense carries a single moment across, and the wrong share is just `(1 - u) / 2` (`passed_twice`).
2. An exchange carries it across as well and leaves nothing behind. The wrong share is nought whatever `u` is, so it tests nothing (`an_exchange_tests_nothing`).
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own.Two.Loss
open Simple (turn val)
open Back (splitter partly)

/-- one moment, at the strip `0` -/
def one_moment : Runs 2 := fun s => if s = 0 then [(true, true)] else []

theorem passed_twice (u : ℝ) : partly u (allOf (splitter 0 1) (allOf (splitter 0 1) one_moment)) 0 = (1 - u) / 2 := by
  rw [fixed_loss u one_moment (Or.inl (by simp [one_moment])) (splitter 0 1) (by simp [splitter]) 0]
  have gone : comesTo (allOf (splitter 0 1) (allOf (splitter 0 1) one_moment) 0) = 0 := by
    simp [allOf, splitter, one_moment, comesTo, turn, val]; ring
  have : shares (allOf (splitter 0 1) (allOf (splitter 0 1) one_moment)) 0 = 0 := by unfold shares; rw [gone]; simp
  rw [this]; ring

theorem an_exchange_tests_nothing (u : ℝ) : let x := allOf [(⟨Equiv.swap 0 1, fun _ => 0⟩ : Doing 2)] one_moment
    partly u x 0 = 0 ∧ partly u x 1 = 1 := by
  intro x
  have e0 : x 0 = [] := by simp [x, allOf, one_moment]
  have e1 : x 1 = [(true, true)] := by simp [x, allOf, one_moment]
  have n1 : comesTo [(true, true)] ≠ 0 := by simp [comesTo, val, Complex.ext_iff]
  constructor
  · unfold partly balls shares; rw [e0]; simp [comesTo]
  · unfold partly balls shares; rw [Fin.sum_univ_two, Fin.sum_univ_two, e0, e1]
    have : normSq (comesTo [(true, true)]) ≠ 0 := by simpa using n1
    have z : normSq (comesTo []) = 0 := by simp [comesTo]
    rw [z, zero_add, div_self this]; simp

end Minimal.Stages.Own.Two.Loss

/-! Names for statements of the article, 360 to 364. -/
namespace Paper
alias theorem360 := Minimal.Stages.Own.Two.Loss.fixed_loss
alias theorem361 := Minimal.Stages.Own.Two.Loss.wrong_place
alias theorem362 := Minimal.Stages.Own.Two.Loss.three_slits_dont_show_it
alias theorem363 := Minimal.Stages.Own.Two.Loss.passed_twice
alias theorem364 := Minimal.Stages.Own.Two.Loss.an_exchange_tests_nothing
end Paper
#print axioms Paper.theorem360
#print axioms Paper.theorem361
#print axioms Paper.theorem362
#print axioms Paper.theorem363
#print axioms Paper.theorem364
