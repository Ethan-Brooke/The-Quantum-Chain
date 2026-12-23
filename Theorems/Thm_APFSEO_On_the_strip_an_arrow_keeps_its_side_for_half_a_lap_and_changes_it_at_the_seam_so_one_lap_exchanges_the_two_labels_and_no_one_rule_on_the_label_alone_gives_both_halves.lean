/-
name: APFSEO_On_the_strip_an_arrow_keeps_its_side_for_half_a_lap_and_changes_it_at_the_seam_so_one_lap_exchanges_the_two_labels_and_no_one_rule_on_the_label_alone_gives_both_halves
title: On the strip an arrow keeps its side for half a lap and changes it at the seam, so one lap exchanges the two labels, and no one rule on the label alone gives both halves
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When does a Mobius flip force a superposition?" (Closet apf-seo/mobius-superposition-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. seam_reverses, advance_is_tick, two_samples, one_lap: the two halves of a lap, and the whole.
 2. samples_distinct, no_common_direction_step: the four samples are apart, and the label alone does not say what comes next.
note: Said of two sampled places on a set, and not of a motion between them. An APF SEO side study. It asks for no change of count. The weights are squared sizes, and no chance is read from them. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheStripWithItsSeamAndFourSampledArrows
import Theorems.Thm_APFSEO_If_one_linear_step_taken_twice_exchanges_two_channels_with_a_sign_or_none_each_channel_goes_half_and_half_at_the_middle_and_a_crossing_put_in_there_changes_the_end
import Definitions.Def_APFSEO_TheTwoChannelsOfTheStripAndALinearStepThatTakenTwiceIsTheExchange

set_option autoImplicit false

namespace MobiusStudy.Band

open APFOccupant.StripForm

theorem seam_reverses (b : Bool) :
    Quot.mk seam (finish, tip b) = Quot.mk seam (start, tip (!b)) := by
  apply Quot.sound
  cases b <;> simp [seam, start, finish, tip]

theorem advance_is_tick (p : Bool × Bool) : advance p = sample (tick p) := by
  rcases p with ⟨b,k⟩
  cases k
  · rfl
  · exact seam_reverses b

theorem cut_sample (b k : Bool) :
    readCut (sample (b,k)) = (if k then (1 : ℝ) / 2 else 0, if b then -1 else 1) := by
  change cut _ = _
  cases k <;> cases b <;> norm_num [cut, tip, mid, start]

/-- In particular, the diagram does not identify opposite arrows at one station. -/
theorem samples_distinct : Function.Injective sample := by
  rintro ⟨b,k⟩ ⟨c,j⟩ h
  have hh := congrArg readCut h
  rw [cut_sample, cut_sample] at hh
  cases b <;> cases k <;> cases c <;> cases j <;> first | rfl | norm_num at hh

theorem label_sample (b k : Bool) :
    label (sample (b,k)) = if b then ket1 else ket0 := by
  rw [label, cut_sample]
  cases b <;> norm_num

theorem two_samples (b : Bool) :
    label (advance (b,false)) = label (sample (b,false)) ∧
    label (advance (b,true)) = reenter (label (sample (b,true))) := by
  simp only [advance_is_tick, tick, label_sample]
  cases b <;> exact ⟨rfl, rfl⟩

theorem one_lap (p : Bool × Bool) :
    label (advance (tick p)) = reenter (label (sample p)) := by
  rcases p with ⟨b,k⟩
  rw [advance_is_tick, clock_countermodel, label_sample, label_sample]
  cases b <;> rfl

/-- After forgetting position, no single function on the direction states,
    even a nonlinear one, implements both observed half-laps. -/
theorem no_common_direction_step (F : Ket → Ket) :
    ¬ ∀ p, F (label (sample p)) = label (advance p) := by
  intro h
  have h₀ := h (false,false)
  have h₁ := h (false,true)
  rw [(two_samples false).1, label_sample] at h₀
  rw [(two_samples false).2, label_sample] at h₁
  have bad : ket0 = reenter ket0 := h₀.symm.trans h₁
  have := congrArg Prod.fst bad
  simp [ket0, reenter] at this

end MobiusStudy.Band
