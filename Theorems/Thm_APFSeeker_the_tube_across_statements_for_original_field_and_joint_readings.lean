/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_the_tube_across_statements_for_original_field_and_joint_readings
title: Tube across in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, TubeAcross141.lean and its original source and build records.
statement: Establishes tube across results for original field and joint readings, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheTubeAcrossForOriginalFieldAndJointReadings

set_option autoImplicit false

namespace Seeker.TubeAcross141

open APFPaper6.TurnRule3 APFPaper6.MarkGrid

open APFOne.AWaysCarrying APFOne.TheHandOfAPlace APFOne.TheKnockTellsTheCell

private theorem baseline : field zero = ⟨-1,-1,3,-1⟩ := by decide

private theorem others (j : Fin 3) : field (adjacent j) =
    (![⟨0,0,1,-1⟩,⟨-1,1,1,-1⟩,⟨0,0,1,1⟩] : Fin 3 → Num4) j := by
  fin_cases j <;> decide

theorem counts : count zero = 10 ∧ ∀ j, count (adjacent j) = 2 := by
  have equation (a : V3) : count a = Complex.normSq (partC false (field a)) := rfl
  constructor
  · rw [equation,baseline,the_count_against_the_axis]
    norm_num
  · intro j
    rw [equation,others]
    fin_cases j <;> norm_num [the_count_against_the_axis]

theorem translationScope : countsAlike cellY ∧ ∀ j, ¬ countsAlike (adjacent j) := by
  refine ⟨under_the_tube_form_every_count_of_every_word_is_alike_one_cell_over,?_⟩
  intro j h
  have e : count (adjacent j) = count zero := h probe zero west false 0
  rw [counts.1,counts.2 j] at e
  norm_num at e

end Seeker.TubeAcross141
