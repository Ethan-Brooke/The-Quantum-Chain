/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_the_far_end_at_the_ends_of_record_the_occupants_fragment_on_n_rings_has_the_far_ends_sound_form_by_clause_11_and_trace_duality_and_its_effects_and_measurements_are_saturated
title: The far end at the ends of record: the occupant's fragment on n rings has the far end's sound form, by
 clause 11's end and trace duality, and its effects and measurements are saturated, by the readout end
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 19:37 Pacific: "Yes", to this seat's question of 19:36: "Should I type the
 join from the thirteen ends into the far end and have the builder count what it takes?" The far end on file: the
 trace-duality theorem for any fragment (Sib, 2 December). The ends of record it is fed from: K2's clause 11 end
 on n rings (states determine the order; effect soundness) and K2's readout end on n rings (the readout algebra is
 every complex map), both of BASIS 61.
status: PROVED (standard axioms). On the occupant's fragment on n rings as the definitions file types it: states
 are numbers of size one, so every state's density is of rank one.
statement: (1) The far end's form of a matrix at a number is the readout layer's. (2) A positive matrix of the
 readout layer is positive for the far end, and (3) the converse. (4) Every effect of the occupant is a positive
 contraction (clause 11's effect soundness). (5) The occupant's fragment on n rings has the far end's sound form,
 items (i) to (iv): each effect a positive contraction, each state a density matrix, each measurement's effects
 summing to one, and each weight the real part of a trace (trace duality). (6) With at least one ring, the
 occupant's effects are exactly the positive contractions (the readout end), and (7) every finite family of
 positive contractions summing to the unit is one of its measurements. (8) The three together.
note: Not shown: that every density matrix is a state (a mixture of numbers is no state of this fragment); items
 (v) and (vi), composites and processes, where K4's and K5's ends would enter; that a weight is a probability;
 that the readout layer's readings are the physical ones beyond clause 10's end. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheOccupantsFragmentOnNRingsItsStatesNumbersOfSizeOneItsEffectsTheReadoutAlgebrasMembersEveryStateReadsBetweenNoughtAndItsSizeAndItsWeightTheStatesReading
import Theorems.Thm_APFSib_K2_clause_11_on_n_rings_states_determine_the_order_an_effect_every_state_reads_between_nought_and_its_size_lies_between_nought_and_the_unit_and_measurements_are_sound
import Theorems.Thm_APFSib_K2_readout_end_on_n_rings_the_closed_readout_quotient_has_kernel_nought_the_readout_algebra_is_every_complex_map_and_its_adjoint_is_walking_back
import Theorems.Thm_APFSib_for_any_fragment_a_matrix_representation_of_its_effects_with_a_positive_unital_functional_for_each_state_gives_the_far_ends_sound_form_by_trace_duality

set_option autoImplicit false

namespace APFSib.TheFarEndAtTheEnds

open APFTarget APFSib.K2Readout APFOccupant.RingWords Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- **1.** The far end's form of a matrix at a number is the readout layer's. -/
theorem the_far_ends_form_is_the_readout_layers_form (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    (∑ i, ∑ j, star (v i) * M i j * v j) = star v ⬝ᵥ (M *ᵥ v) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]

/-- **2.** A positive matrix of the readout layer is positive for the far end. -/
theorem a_positive_matrix_of_the_readout_layer_is_positive_for_the_far_end {M : Matrix (Fin n) (Fin n) ℂ}
    (h : M.PosSemidef) : Pos M := by
  obtain ⟨hM, hy⟩ := (states_determine_the_order M).mp h
  refine ⟨fun i j => ?_, fun v => ?_⟩
  · have := congrFun (congrFun hM j) i
    rw [conjTranspose_apply] at this
    exact this.symm
  · rw [the_far_ends_form_is_the_readout_layers_form]
    exact hy v

/-- **3.** A positive matrix for the far end is positive in the readout layer. -/
theorem a_positive_matrix_for_the_far_end_is_positive_in_the_readout_layer {M : Matrix (Fin n) (Fin n) ℂ}
    (h : Pos M) : M.PosSemidef := by
  refine (states_determine_the_order M).mpr ⟨?_, fun y => ?_⟩
  · ext i j
    rw [conjTranspose_apply]
    exact (h.1 j i).symm
  · have := h.2 y
    rw [the_far_ends_form_is_the_readout_layers_form] at this
    exact this

/-- **4.** Every effect of the occupant is a positive contraction: clause 11's effect soundness. -/
theorem an_effect_of_the_occupant_is_a_positive_contraction (x : OccEf n) : PosContraction x.1 := by
  obtain ⟨h0, h1⟩ := effect_soundness x.1 x.2.2.1 x.2.2.2
  exact ⟨a_positive_matrix_of_the_readout_layer_is_positive_for_the_far_end h0,
    a_positive_matrix_of_the_readout_layer_is_positive_for_the_far_end h1⟩

/-- **5.** The occupant's fragment on `n` rings has the far end's sound form, items (i) to (iv), by trace
duality. -/
theorem the_occupants_fragment_on_n_rings_has_the_far_ends_sound_form :
    SoundTarget (occupantFragment n) := by
  refine APFSib.TraceDualityThm.for_any_fragment_effects_and_positive_unital_functionals_give_the_far_ends_sound_form
    (occupantFragment n) n (fun x => x.1) (fun s => complexForm s.1)
    an_effect_of_the_occupant_is_a_positive_contraction (fun m => m.2.2) (fun s A => ?_) (fun s A hA => ?_)
    (fun s => ?_) (fun s x => rfl)
  · have hct : ct A = Aᴴ := by
      ext i j
      rfl
    show star s.1 ⬝ᵥ (ct A *ᵥ s.1) = star (star s.1 ⬝ᵥ (A *ᵥ s.1))
    rw [hct]
    conv_rhs => rw [star_dotProduct, star_mulVec, ← dotProduct_mulVec, star_star]
  · have := hA.2 s.1
    rw [the_far_ends_form_is_the_readout_layers_form] at this
    exact this
  · apply Complex.ext
    · exact s.2
    · exact the_form_of_a_self_adjoint_matrix_is_real 1 conjTranspose_one s.1

/-- **6.** With at least one ring, the occupant's effects are exactly the positive contractions: the readout
end's algebra is every complex map. -/
theorem the_occupants_effects_are_exactly_the_positive_contractions (hn : 0 < n)
    (E : Matrix (Fin n) (Fin n) ℂ) : (∃ x : OccEf n, x.1 = E) ↔ PosContraction E := by
  constructor
  · rintro ⟨x, rfl⟩
    exact an_effect_of_the_occupant_is_a_positive_contraction x
  · intro h
    obtain ⟨N, -, -, -, -, -, hGen, -⟩ := the_K2_readout_end_on_n_rings hn
    have h0 := a_positive_matrix_for_the_far_end_is_positive_in_the_readout_layer h.1
    have h1 := a_positive_matrix_for_the_far_end_is_positive_in_the_readout_layer h.2
    have hE : E ∈ Gen n := by
      rw [hGen]
      exact Algebra.mem_top
    refine ⟨⟨E, hE, h0.1, fun y => ⟨((states_determine_the_order E).mp h0).2 y, ?_⟩⟩, rfl⟩
    have := ((states_determine_the_order (1 - E)).mp h1).2 y
    rw [map_sub] at this
    linarith

/-- **7.** With at least one ring, every finite family of positive contractions summing to the unit is one of
the occupant's measurements, outcome for outcome. -/
theorem every_family_of_positive_contractions_summing_to_the_unit_is_a_measurement_of_the_occupant
    (hn : 0 < n) (k : ℕ) (Es : Fin k → Matrix (Fin n) (Fin n) ℂ) (hEs : ∀ i, PosContraction (Es i))
    (hsum : ∑ i, Es i = 1) :
    ∃ (m : OccMs n) (σ : Fin m.1 ≃ Fin k), ∀ o, (m.2.1 o).1 = Es (σ o) := by
  choose x hx using fun i => (the_occupants_effects_are_exactly_the_positive_contractions hn (Es i)).mpr (hEs i)
  refine ⟨⟨k, ⟨x, ?_⟩⟩, Equiv.refl _, fun o => hx o⟩
  simp only [hx]
  exact hsum

/-- **8. The far end at the ends of record, on `n` rings.** The occupant's fragment has the far end's sound
form; its effects are exactly the positive contractions; and every finite family of positive contractions
summing to the unit is one of its measurements. -/
theorem the_far_end_at_the_ends_of_record_on_n_rings (hn : 0 < n) :
    SoundTarget (occupantFragment n) ∧
      (∀ E : Matrix (Fin n) (Fin n) ℂ, (∃ x : OccEf n, x.1 = E) ↔ PosContraction E) ∧
      (∀ (k : ℕ) (Es : Fin k → Matrix (Fin n) (Fin n) ℂ), (∀ i, PosContraction (Es i)) → ∑ i, Es i = 1 →
        ∃ (m : OccMs n) (σ : Fin m.1 ≃ Fin k), ∀ o, (m.2.1 o).1 = Es (σ o)) :=
  ⟨the_occupants_fragment_on_n_rings_has_the_far_ends_sound_form,
    the_occupants_effects_are_exactly_the_positive_contractions hn,
    every_family_of_positive_contractions_summing_to_the_unit_is_a_measurement_of_the_occupant hn⟩

end APFSib.TheFarEndAtTheEnds
