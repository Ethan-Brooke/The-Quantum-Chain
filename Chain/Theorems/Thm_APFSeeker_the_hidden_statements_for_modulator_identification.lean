/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_the_hidden_statements_for_modulator_identification
title: Hidden in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, Hidden150.lean and its original source and build records.
statement: Every gate on the original eight addresses agrees under an arbitrary input schedule from any nine-gate raw state, regardless of the initial ninth bit.
-/
import Definitions.Def_APFSeeker_TheHiddenForModulatorIdentification

set_option autoImplicit false

open LawsOfForm

open Seeker.Interface149 (Phase input eight)

namespace Seeker.Hidden150

theorem visibleStep (a : Bool) (s : State) :
    visible (step a s) = eightStep a (visible s) := by
  funext i
  simp [step,visible]

/-- Every gate on the original eight addresses agrees under an arbitrary input
schedule from any nine-gate raw state, regardless of the initial ninth bit. -/
theorem visibleSchedule (w : List Bool) (s : State) :
    visible (drive step w s) = drive eightStep w (visible s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact (ih (step a s)).trans (congrArg (drive eightStep w) (visibleStep a s))

theorem visibleHeld (p : Phase) : visible (held p) = eight p := by
  funext i
  simp [visible,held]

theorem allHeld : ∀ (a : Bool) (s : State), step a s = s ↔
    ∃! p : Phase, input p = a ∧ held p = s := by
  unfold ExistsUnique
  decide +kernel

theorem phaseRun : ∀ p : Phase,
    step (input p) (held p) = held p ∧
    settle step (!(input p)) 4 (held p) = held (p+1) := by decide +kernel

theorem differentSizes :
    (support (held 0)).card = 4 ∧ (support (held 2)).card = 3 := by decide +kernel

theorem noWiringTurn : ¬ Seeker.History149.HasWiringTurn step := by
  rintro ⟨r,inj,_,twoKnocks⟩
  have actual : settle step (input 2) 4 (settle step (!(input 2)) 4 (held 2)) = held 0 :=
    by decide +kernel
  have reflect := twoKnocks (input 2) (held 2) (phaseRun 2).1
  rw [actual] at reflect
  have inc : (support (held 0)).image r ⊆ support (held 2) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have lit := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (congrFun reflect i).symm.trans lit⟩
  have tooMany := Finset.card_le_card inc
  rw [Finset.card_image_of_injective _ inj,differentSizes.1,differentSizes.2] at tooMany
  omega

end Seeker.Hidden150
