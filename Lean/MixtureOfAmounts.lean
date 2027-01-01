/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import NotLost
import NoTraces

/-!
**A mixture of two quantities is not a mixture of their shares.** The square plus the number of moments is a quantity that is not lost, in the sense of `NotLost.lean`. Its shares in two runs are 5/6 and 3/5. No single visibility in (S9.4) gives both (`mixture`).
-/

set_option autoImplicit false
open Complex
namespace Minimal.Stages.Own.Two.Traces.Mixture
open Amount OneForThree

/-- the square plus the number of moments -/
noncomputable def raw (l : Strip) : ℝ := 1 * normSq (comesTo l) + 1 * l.length

def firstRun (i : Fin 2) : Strip :=
  if i = 0 then [(true,true),(true,true)] else [(true,true),(false,false)]
def secondRun (i : Fin 2) : Strip :=
  if i = 0 then [(true,true)] else [(true,true),(false,false)]

/-- **A mixture of quantities is not one of shares.** The shares of the square plus the number of moments are not those of (S9.4) with any single visibility -/
theorem mixture :
    NotLost raw ∧ NotAll firstRun ∧ NotAll secondRun ∧
    Amount.shareOf raw firstRun 0 = 5/6 ∧ Amount.shareOf raw secondRun 0 = 3/5 ∧
    ¬ ∃ u : ℝ, ∀ x : Runs 2, NotAll x → Amount.shareOf raw x = Back.partly u x := by
  have x : NotAll firstRun := by
    refine ⟨0, fun h => ?_⟩
    have k := square_two
    change comesTo [(true,true),(true,true)] = 0 at h
    rw [h, normSq_zero] at k
    norm_num at k
  have y : NotAll secondRun := by
    refine ⟨0, fun h => ?_⟩
    have k := square_one
    change comesTo [(true,true)] = 0 at h
    rw [h, normSq_zero] at k
    norm_num at k
  have h : normSq (comesTo [(true,true),(false,false)]) = 0 := by
    norm_num [comesTo, Simple.val, normSq_apply]
  have h1 : Amount.shareOf raw firstRun 0 = 5/6 := by
    norm_num [Amount.shareOf, raw, Fin.sum_univ_two, firstRun, square_two, h]
  have h2 : Amount.shareOf raw secondRun 0 = 3/5 := by
    norm_num [Amount.shareOf, raw, Fin.sum_univ_two, secondRun, square_one, h]
  refine ⟨every_mixture 1 1, x, y, h1, h2, ?_⟩
  rintro ⟨u, hu⟩
  rw [hu firstRun x] at h1
  rw [hu secondRun y] at h2
  norm_num [Back.partly, shares, balls, Fin.sum_univ_two, firstRun, secondRun, square_two,
    square_one, h] at h1 h2
  linarith

end Minimal.Stages.Own.Two.Traces.Mixture
