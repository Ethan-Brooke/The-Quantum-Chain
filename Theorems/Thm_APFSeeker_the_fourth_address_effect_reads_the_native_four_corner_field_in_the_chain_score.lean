/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_fourth_address_effect_reads_the_native_four_corner_field_in_the_chain_score
title: The chain's unnormalized state reads the weight selected by the fourth-address make
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, the native joint, Sib's four-corner reading and second-way making.
status: At each incoming field position on the original two-way grid.
statement: The Gaussian field number embeds as the four-corner joint. Its K2 effect score equals the unnormalized weight of the part kept by the original making.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheFourthAddressFieldNumberAndItsEffectOnTheFourCorners
import Theorems.Thm_APFSeeker_the_local_fourth_address_score_is_positive_exactly_on_the_native_field_support

set_option autoImplicit false
open Matrix
open APFPaper6.TwoWays (Joint2 gained)
open APFSib.JointBridge (corners jvec)
open APFSib.Place (Ix toC makingM wform stateAt)
open APFOccupant.RingWords (toCN)

namespace Seeker.Field121

theorem embeddedNumber (J : Joint2) : toCN (fieldNumber J) = jvec J := by
  funext k
  change (APFSib.JointsAsMatrices.toM J (corners.symm k).1 (corners.symm k).2 : ℂ) =
    toC J (corners.symm k)
  obtain ⟨a,b⟩ := corners.symm k
  fin_cases a <;> fin_cases b <;> apply GaussianInt.toComplex_def₂

/-- Renumbering the same four entries preserves the unnormalized state score. -/
theorem scoreAsWeightForm (J : Joint2) :
    APFSib.K2Readout.state (toCN (fieldNumber J)) addressEffect =
      wform (toC J) (makingM false true *ᵥ toC J) := by
  rw [embeddedNumber]
  let u := toC J
  let M := makingM false true
  change (star (u ∘ corners.symm) ⬝ᵥ
    (M.submatrix corners.symm corners.symm *ᵥ (u ∘ corners.symm))).re = (star u ⬝ᵥ (M *ᵥ u)).re
  rw [submatrix_mulVec_equiv M (u ∘ corners.symm) corners.symm corners.symm]
  have undo : (u ∘ corners.symm) ∘ corners.symm.symm = u := by
    funext i
    simp
  rw [undo]
  change ((star u) ∘ corners.symm ⬝ᵥ (M *ᵥ u) ∘ corners.symm).re = _
  rw [comp_equiv_dotProduct_comp_equiv]

/-- Normalization is explicit. The original K2 state supplies the numerator. -/
theorem normalizedScore (J : Joint2) :
    stateAt (toC J) (makingM false true) =
      APFSib.K2Readout.state (toCN (fieldNumber J)) addressEffect / wform (toC J) (toC J) := by
  rw [scoreAsWeightForm]
  rfl

/-- The level zero used here is fixed before choosing a trial. -/
theorem rawPositive (J : Joint2) :
    0 < APFSib.K2Readout.state (toCN (fieldNumber J)) addressEffect ↔
      APFPaper6.TwoWays.secondOpen true J := by
  have bound := APFSib.Place.each_making_is_an_effect false true (toC J)
  rw [← scoreAsWeightForm] at bound
  have weight := APFSib.Place.the_weight_form_of_a_thing_with_itself_is_never_below_nought (toC J)
  rw [← localPositive, normalizedScore]
  constructor
  · intro pos
    exact div_pos pos (lt_of_lt_of_le pos bound.2)
  · intro pos
    rcases div_pos_iff.mp pos with both | both
    · exact both.1
    · exact (not_lt_of_ge weight both.2).elim

theorem rawZero (J : Joint2) :
    APFSib.K2Readout.state (toCN (fieldNumber J)) addressEffect = 0 ↔
      ¬ APFPaper6.TwoWays.secondOpen true J := by
  have nonneg := (APFSib.Place.each_making_is_an_effect false true (toC J)).1
  rw [← scoreAsWeightForm] at nonneg
  rw [← rawPositive, not_lt]
  exact ⟨fun h => h.le, fun h => le_antisymm h nonneg⟩

end Seeker.Field121
