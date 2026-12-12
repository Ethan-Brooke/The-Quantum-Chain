/-
APF research tree candidate, December 11, 2026.
name: APFSeeker_the_two_reached_held_trials_agree_on_every_single_way_score_and_separate_on_a_joint_setting
title: At the two held cuts all individual matrix readings agree and a joint setting separates
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the held cuts of the actual original trial, the supplied one-place matrix reading and the two-place reconstruction in 129.
statement: Each single-way numerical score at either settled home is half the real trace of its matrix. A two-place tube setting separates the two joints. These are predictions on the reached states.
-/
import Theorems.Thm_APFSeeker_both_held_readings_are_reached_on_the_original_trial_and_do_not_determine_its_joint
import Theorems.Thm_APFSeeker_the_two_place_reading_applies_to_the_prepared_and_served_joints_with_distinct_results

set_option autoImplicit false
open APFPaper6 APFOne APFSib.Place
open APFOne.TicksBeforePair (site)
open APFOne.TwoPlaces APFOne.TubeForm
open Seeker.Match128 (finished)
open Seeker.Return (settled)

namespace Seeker.OneWayScore131

theorem marginal (b : Bool) (m : Contact.Memory) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    let ψ := toC ((settled (finished b m)).1.2 site site)
    let mean := ((A 0 0).re + (A 1 1).re) / 2
    stateAt ψ (firstM A) = mean ∧ stateAt ψ (secondM A) = mean := by
  dsimp only
  rw [(HeldReadings131.heldOnField b m).1, Match128.finishedField128, TwoWaysGrid.onlyAtJ,
    if_pos ⟨rfl,rfl⟩]
  cases b <;> constructor <;>
    norm_num [stateAt, wform, firstM, secondM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply, toC, cpart, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.star_def] <;> ring

local notation "W" => jointWeightAt2 tubeFormLinks site site

/-- Evaluate one particular joint setting on both reached fields using the installed R4 matrices. -/
theorem atTwoThree (b : Bool) (m : Contact.Memory) :
    W 2 3 ((settled (finished b m)).1.2 site site) = if b then 16384 else 0 := by
  rw [(HeldReadings131.heldOnField b m).1, Match128.finishedField128, TwoWaysGrid.onlyAtJ,
    if_pos ⟨rfl,rfl⟩, jointWeightAt2, both_ways_contexts_at_two_places_act_by_their_matrices]
  rw [show TubeJoint.ctxMatAt site 2 = TubeJoint.F00 from rfl,
    show TubeJoint.ctxMatAt site 3 = TubeJoint.P00 from rfl,
    show ix (TubeJoint.ctxSideAt site 2) = 1 from rfl,
    show ix (TubeJoint.ctxSideAt site 3) = 0 from rfl, ← Matrix.mulVec_mulVec]
  cases b <;>
    norm_num [firstM, secondM, TubeJoint.F00, TubeJoint.P00, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, toC, cpart, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]

theorem jointSetting (m : Contact.Memory) :
    let F := (settled (finished false m)).1.2 site site
    let G := (settled (finished true m)).1.2 site site
    ∃ c d, W c d F * (W 0 0 G + W 0 1 G + W 1 0 G + W 1 1 G) ≠
      W c d G * (W 0 0 F + W 0 1 F + W 1 0 F + W 1 1 F) := by
  dsimp only
  rw [(HeldReadings131.heldOnField false m).1, (HeldReadings131.heldOnField true m).1]
  by_contra! equal
  have ray := (Consumer129.reconstruction false m _ (Consumer129.servedNonzero true m)).mp equal
  have different := HeldReadings131.distinctRays m
  dsimp only at different
  rw [(HeldReadings131.heldOnField false m).1, (HeldReadings131.heldOnField true m).1] at different
  exact different ray

end Seeker.OneWayScore131
