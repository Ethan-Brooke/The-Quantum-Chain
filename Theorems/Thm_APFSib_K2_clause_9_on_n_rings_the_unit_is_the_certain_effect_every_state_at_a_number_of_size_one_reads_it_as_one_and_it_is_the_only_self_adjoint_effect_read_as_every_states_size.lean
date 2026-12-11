/-
APF Foundation Ledger — theorem node (Sib, K2 readout pass 4, 2026-12-10; not gated, not reviewed)
name: APFSib_K2_clause_9_on_n_rings_the_unit_is_the_certain_effect_every_state_at_a_number_of_size_one_reads_it_as_one_and_it_is_the_only_self_adjoint_effect_read_as_every_states_size
title: K2's clause 9 on n rings: the unit is the certain effect; every state at a number of size one reads it as one; and it is the only self-adjoint effect read as every state's size
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-10 21:10 ("Proceed as advised"), on call B (a) of this seat's tee-up of 3
 December: clause 9, certain-effect/discard typing, read as a certain effect, a self-adjoint class that every
 state reads as one and that each measurement's effects sum to, sent by the representation to the unit; "discard"
 is that certain effect. Built on K2 readout passes 1 and 3.
status: PROVED (standard axioms). On the place's number on n held rings.
statement: (1) The unit is self-adjoint. (2) Every state at a number of size one reads the unit as one. (3)
 Effects summing to the unit are read by every state of size one as weights summing to one. (4) A self-adjoint
 matrix every state reads as nought is nought. (5) A self-adjoint effect that every state reads as it reads
 the unit is the unit: the certain effect is unique. (6) Self-adjointness is needed: the unit plus its quarter
 turn is read by every state as the unit is, and is not the unit.
note: "Distinct in type from the identity channel" is a rule of the construction, that an effect is not a
 process, and carries no theorem; it is not typed. Nothing here says a weight is a probability. Item (6) is
 the same fact as pass 3's item on the quarter turn: states do not see it. Not shown: clause 10.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_K2_clause_7_on_n_rings_two_runs_are_told_apart_by_a_completed_context_exactly_when_they_differ_by_more_than_a_common_phase_and_states_alone_do_not_separate

set_option autoImplicit false

namespace APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread Matrix Complex

variable {n : ℕ}

/-- The state at a sum, by parts. -/
theorem state_add (x y : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    state (x + y) M = state x M + state y M + twoEnded x y M + twoEnded y x M := by
  simp only [state, twoEnded, LinearMap.coe_mk, AddHom.coe_mk, mulVec_add, star_add, add_dotProduct,
    dotProduct_add, add_re]
  ring

/-- **1.** The unit is self-adjoint. -/
theorem the_unit_is_self_adjoint : (1 : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := conjTranspose_one

/-- **2.** Every state at a number of size one reads the unit as one. -/
theorem every_state_of_size_one_reads_the_unit_as_one (y : Fin n → ℂ) (hy : star y ⬝ᵥ y = 1) :
    state y 1 = 1 := by
  simp [state, twoEnded, hy]

/-- **3.** Effects that sum to the unit are read, by every state of size one, as weights summing to one. -/
theorem a_measurement_is_read_as_weights_summing_to_one {ι : Type*} (s : Finset ι)
    (E : ι → Matrix (Fin n) (Fin n) ℂ) (hE : ∑ k ∈ s, E k = 1) (y : Fin n → ℂ) (hy : star y ⬝ᵥ y = 1) :
    ∑ k ∈ s, state y (E k) = 1 := by
  rw [← map_sum, hE, every_state_of_size_one_reads_the_unit_as_one y hy]

/-- **4.** A self-adjoint matrix that every state reads as nought is nought. -/
theorem a_self_adjoint_matrix_every_state_reads_as_nought_is_nought (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : Aᴴ = A) (h : ∀ y, state y A = 0) : A = 0 := by
  rw [← the_score_null_space_is_nought]
  rintro σ ⟨⟨x, y⟩, rfl⟩
  have hs := state_add x y A
  have hyx : twoEnded y x A = twoEnded x y A := by
    rw [← twoEnded_adjoint, hA]
  rw [h, h, h, hyx] at hs
  simp only at hs ⊢
  linarith

/-- **5. The certain effect is the unit.** A self-adjoint effect that every state reads as the state's own
size, as it reads the unit, is the unit. -/
theorem the_certain_effect_is_the_unit (E : Matrix (Fin n) (Fin n) ℂ) (hE : Eᴴ = E)
    (h : ∀ y, state y E = state y 1) : E = 1 := by
  have := a_self_adjoint_matrix_every_state_reads_as_nought_is_nought (E - 1)
    (by rw [conjTranspose_sub, hE, conjTranspose_one]) (fun y => by rw [map_sub, h, sub_self])
  exact sub_eq_zero.mp this

/-- **6.** Self-adjointness is needed: the unit plus its quarter turn is read by every state as the unit is,
and it is not the unit. -/
theorem the_unit_plus_its_quarter_turn_is_read_as_the_unit (y : Fin n → ℂ) :
    state y (1 + I • (1 : Matrix (Fin n) (Fin n) ℂ)) = state y 1 := by
  rw [map_add, every_state_reads_the_quarter_turn_of_the_unit_as_nought, add_zero]

theorem the_unit_plus_its_quarter_turn_is_not_the_unit (hn : 0 < n) :
    1 + I • (1 : Matrix (Fin n) (Fin n) ℂ) ≠ 1 := by
  intro h
  exact the_quarter_turn_of_the_unit_is_not_nought hn (by simpa using h)

end APFSib.K2Readout
