/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_the_stance_statements_for_original_field_and_joint_readings
title: Stance in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, Stance141.lean and its original source and build records.
statement: A recorded place in Builder's one-per-place sheared tiling reads true at stance one with its label fixed, whereas the transported label reads false.
-/
import Definitions.Def_APFSeeker_TheStanceForOriginalFieldAndJointReadings

set_option autoImplicit false

namespace Seeker.Stance141

open APFOccupant.OneRound APFOccupant.NoRecordOfTheRound APFOne.TilingUnderH

open APFSib.RecordBlindRoute

open Classical

theorem allFixed (W : Set (ℤ × ℤ)) (keeps : (ZMod 4 → ZMod 4) → ℤ × ℤ → Prop) :
    B06LastSentence keeps (· ∈ W) (addressed W) := fun _ _ _ _ _ => rfl

theorem sameAtLaunch (W : Set (ℤ × ℤ)) (s0 s : ℤ × ℤ) :
    addressed W s 0 = readAt W s0 s 0 := by simp [addressed,readAt,roundsAbout]

/-- A recorded place in Builder's one-per-place sheared tiling reads true at stance
one with its label fixed, whereas the transported label reads false. -/
theorem atOne :
    (2,0) ∈ shearedTiling ∧ addressed shearedTiling (2,0) (roundStep 0) = true ∧
      readAt shearedTiling (0,0) (2,0) (roundStep 0) = false := by
  have h : (roundStep 0 : ZMod 4).val = 1 := rfl
  simp [addressed,readAt,roundsAbout,h,rotSq,shearedTiling]

theorem absentIdentification :
    K shearedTiling ∧ ¬ KeptByTheRound shearedTiling (0,0) ∧
    ∀ keeps : (ZMod 4 → ZMod 4) → ℤ × ℤ → Prop, KeepsNoRecord keeps roundStep →
      B06LastSentence keeps (· ∈ shearedTiling) (addressed shearedTiling) ∧
      ¬ B06LastSentence keeps (· ∈ shearedTiling) (readAt shearedTiling (0,0)) := by
  refine ⟨the_sheared_tiling_meets_K, ?_, ?_⟩
  · intro preserved
    have h := preserved (2,0) atOne.1
    norm_num [rotSq,shearedTiling] at h
  · intro keeps hn
    refine ⟨allFixed _ _,?_⟩
    intro assumed
    have e := assumed roundStep hn (2,0) atOne.1 0
    have e0 : readAt shearedTiling (0,0) (2,0) 0 = true := by
      rw [← sameAtLaunch]; simp [addressed, atOne.1]
    rw [atOne.2.2,e0] at e
    contradiction

end Seeker.Stance141
