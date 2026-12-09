/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-05; not gated, not reviewed)
name: APFPaper5_the_join_to_the_far_end_the_knock_is_the_carriers_i_near_side_numbers_are_phases_far_side_numbers_turn_the_carrier_and_together_they_make_every_matrix_of_it
title: The join to the far end. The knock is the carrier's i; numbers from the near side are phases, numbers from
 the far side turn the carrier, and together they make every matrix of it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 20:48 Pacific: "Proceed", to this seat's question:
 shall I go on to the join to the far end? A direction; not a ruling. The far end's complex sound form
 (Def_APFTarget_TheFarEndsComplexSoundForm..., record 100): the readout algebra on the carrier, with its image
 closed under multiplication by i. The bridge of 28 November (Def_APFBridge_OneWayAtAPlace...): a number read as
 two complex numbers, vec, on a carrier of rank two, which meets the sound target. The turn in place
 (Def_APFPaper6_ATurnInPlace): the product by a number from the near side. Row 433, statement 16: some whole
 power of the gate's turn comes near every point of the circle. Sib, MSG 155: both seats' typed links sit on one
 side in each world; which side is not ruled.
status: PROVED. No definition is added. Every statement is of the bridge's reading of a number, vec, as defined
 on 28 November, and of the grid's product.
statement: in words.
 1. The knock is the far end's i: the turn in place by the unit, read on the carrier, is multiplication by i.
 2. From the near side, a number on one heading is a complex scalar on the carrier.
 3. From the far side, every number is a complex-linear map of the carrier: the matrix of its two complex parts
    and their mirrors.
 4. The knock passes through every matrix of the carrier, so through every far-side product; done twice it is
    the reverse.
 5. Every complex two by two matrix is a far-side matrix plus i times another. So the far side and the knock
    together make the carrier's whole matrix algebra, and its image is closed under i: the shape of the far
    end's complex sound form.
 6. The far-side reading is faithful: two numbers with one far-side matrix are one number; the determinant of a
    number's far-side matrix is its weight.
 7. From the near side, the gate's turns come near every phase of every vector of the carrier.
 8. From the far side, a number on one heading turns the carrier's two parts opposite ways; the gate's turns
    come near every such turn.
 9. The far end's readings (the bridge's ket) do not see a phase from the near side, and do see a turn from the
    far side.
note: What it shows. Through the bridge's reading, the chain's knock is the far end's i: central on the carrier,
 square minus one, and with the far-side products it makes every matrix of the carrier. The circle of row 436
 lands on the far end in one of two ways. From the near side, it is the circle of phases, which no reading of
 the far end sees. From the far side, it is a circle of turns of the carrier, which the readings see. WHAT IT
 DOES NOT SHOW. Which side a loop's turn acts from: not ruled (record 121; Sib, MSG 155). That the bridge's
 reading is forced: it is the bridge of 28 November, said of the supplied one world. That this is the far
 end's ComplexReadoutRep for a given fragment: with the readout algebra the carrier's whole matrix algebra the
 form is met by the identity, which says little; statement 5 is what has content. Born, the transfer and the
 carrier gap are not touched. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBridge_OneWayAtAPlaceAsPaper5sFragmentMixturesOfNumbersHeldThereAndWordsReadAtEveryPlaceAndSide
import Definitions.Def_APFPaper6_ATurnInPlace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Theorems.Thm_APFPaper5_the_circle_from_one_gate_a_tally_of_three_held_ways_against_its_mirror_turns_by_a_gate_of_infinite_order_whose_bounded_orbit_acts_effectively_and_comes_near_every_point

set_option autoImplicit false

namespace APFPaper5.TheJoinToTheFarEnd

open APFPaper6.TurnRule3 APFBridge Complex

/-- **1. The knock is the far end's i.** Read through the bridge as two complex numbers, the turn in place by the
unit, from the near side, is multiplication by `i`. -/
theorem the_knock_read_on_the_carrier_is_multiplication_by_i (q : Num4) :
    vec (turnInPlace ⟨0, 1, 0, 0⟩ q) = I • vec q := by
  funext n
  fin_cases n <;> simp [vec, cpart, turnInPlace, qmul] <;> apply Complex.ext <;> simp

/-- **2. From the near side, a number on one heading is a complex scalar on the carrier.** -/
theorem from_the_near_side_a_number_on_one_heading_is_a_complex_scalar_on_the_carrier (a b : ℤ) (q : Num4) :
    vec (qmul ⟨a, b, 0, 0⟩ q) = (⟨a, b⟩ : ℂ) • vec q := by
  funext n
  fin_cases n <;> simp [vec, cpart, qmul] <;> apply Complex.ext <;> simp

/-- **3. From the far side, every number is a complex-linear map of the carrier:** the matrix with the number's
two complex parts and their mirrors. -/
theorem from_the_far_side_every_number_is_a_complex_linear_map_of_the_carrier (q w : Num4) :
    vec (qmul q w) =
      (!![cpart true w, -star (cpart false w); cpart false w, star (cpart true w)]).mulVec (vec q) := by
  funext n
  fin_cases n <;> simp [vec, cpart, qmul, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    apply Complex.ext <;> simp <;> ring

/-- **4. The knock is central on the carrier, and done twice it is the reverse.** It passes through every complex
matrix, so through every product from the far side. -/
theorem the_knock_passes_through_every_matrix_of_the_carrier_and_twice_is_the_reverse
    (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    M.mulVec (I • v) = I • M.mulVec v ∧ I • (I • v) = -v := by
  refine ⟨Matrix.mulVec_smul M I v, ?_⟩
  rw [smul_smul, I_mul_I, neg_one_smul]

/-- **5. The far side and the knock together make every matrix of the carrier.** Every complex two by two matrix
is a far-side matrix plus `i` times another. -/
theorem every_matrix_of_the_carrier_is_a_far_side_matrix_plus_i_times_another (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ α β γ δ : ℂ, A = !![α, -star β; β, star α] + I • !![γ, -star δ; δ, star γ] := by
  refine ⟨(A 0 0 + star (A 1 1)) / 2, (A 1 0 - star (A 0 1)) / 2,
    (A 0 0 - star (A 1 1)) / (2 * I), (A 1 0 + star (A 0 1)) / (2 * I), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.add_apply] <;> field_simp <;>
    apply Complex.ext <;> simp <;> ring

/-- **6. The far-side reading is faithful.** Two numbers with one far-side matrix are one number; and the
determinant of a number's far-side matrix is its weight. -/
theorem the_far_side_reading_is_faithful_and_its_determinant_is_the_weight (w w' : Num4)
    (h : (!![cpart true w, -star (cpart false w); cpart false w, star (cpart true w)] :
      Matrix (Fin 2) (Fin 2) ℂ) =
      !![cpart true w', -star (cpart false w'); cpart false w', star (cpart true w')]) :
    w = w' ∧ Matrix.det (!![cpart true w, -star (cpart false w); cpart false w, star (cpart true w)] :
      Matrix (Fin 2) (Fin 2) ℂ) = (weight w : ℂ) := by
  have h00 := congrFun (congrFun h 0) 0
  have h10 := congrFun (congrFun h 1) 0
  simp [cpart, Complex.ext_iff] at h00 h10
  refine ⟨?_, ?_⟩
  · obtain ⟨r, x, y, z⟩ := w
    obtain ⟨r', x', y', z'⟩ := w'
    simp only at h00 h10
    obtain ⟨h1, h2⟩ := h00
    obtain ⟨h3, h4⟩ := h10
    exact_mod_cast (by rw [h1, h2, h3, h4] : (⟨r, x, y, z⟩ : Num4) = ⟨r', x', y', z'⟩)
  · rw [Matrix.det_fin_two_of]
    simp only [cpart, weight]
    push_cast
    apply Complex.ext <;> simp [pow_two] <;> ring

/-- **7. The circle of turns, from the near side, is the far end's circle of phases.** For every vector of the
carrier, every point of the circle and every size, some whole power of the gate's turn, as a scalar, brings the
vector nearer than that size to the vector turned by that point. -/
theorem from_the_near_side_the_gates_turns_come_near_every_phase_of_every_vector_of_the_carrier (T : Circle)
    (hT : (T : ℂ) * (1 - 3 * I) = 1 + 3 * I) (v : Fin 2 → ℂ) (u : Circle) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℤ, ‖(T : ℂ) ^ n • v - (u : ℂ) • v‖ < ε := by
  have hv : 0 < ‖v‖ + 1 := by positivity
  obtain ⟨n, hn⟩ := APFPaper5.TheCircle.every_point_of_the_circle_is_come_near_by_a_whole_power_of_the_gates_turn
    T hT u (ε / (‖v‖ + 1)) (div_pos hε hv)
  refine ⟨n, ?_⟩
  rw [← sub_smul, norm_smul]
  calc ‖(T : ℂ) ^ n - u‖ * ‖v‖ ≤ ‖(T : ℂ) ^ n - u‖ * (‖v‖ + 1) := by
        gcongr; linarith
    _ < ε / (‖v‖ + 1) * (‖v‖ + 1) := by gcongr
    _ = ε := by field_simp

/-- **8. From the far side, a number on one heading is a turn of the carrier with its two parts turned opposite
ways; the gate's turns come near every such turn.** -/
theorem from_the_far_side_a_number_on_one_heading_turns_the_carriers_two_parts_opposite_ways_and_the_gates_turns_come_near_every_such
    (a b : ℤ) (T : Circle) (hT : (T : ℂ) * (1 - 3 * I) = 1 + 3 * I) (u : Circle) (ε : ℝ) (hε : 0 < ε) :
    (!![cpart true ⟨a, b, 0, 0⟩, -star (cpart false ⟨a, b, 0, 0⟩); cpart false ⟨a, b, 0, 0⟩,
        star (cpart true ⟨a, b, 0, 0⟩)] : Matrix (Fin 2) (Fin 2) ℂ) = !![⟨a, b⟩, 0; 0, star ⟨a, b⟩] ∧
    ∃ n : ℤ, ‖(T : ℂ) ^ n - u‖ < ε ∧ ‖star ((T : ℂ) ^ n) - star (u : ℂ)‖ < ε := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [cpart] <;> rfl, ?_⟩
  obtain ⟨n, hn⟩ := APFPaper5.TheCircle.every_point_of_the_circle_is_come_near_by_a_whole_power_of_the_gates_turn
    T hT u ε hε
  exact ⟨n, hn, by rw [← star_sub, norm_star]; exact hn⟩

/-- **9. The far end's readings do not see a phase from the near side, and do see a turn from the far side.** -/
theorem the_far_ends_readings_do_not_see_a_near_side_phase_and_do_see_a_far_side_turn :
    (∀ (u : Circle) (v : Fin 2 → ℂ), ket ((u : ℂ) • v) = ket v) ∧
      ket ((!![I, 0; 0, star I] : Matrix (Fin 2) (Fin 2) ℂ).mulVec ![1, 1]) ≠ ket ![1, 1] := by
  refine ⟨fun u v => ?_, ?_⟩
  · funext i j
    simp only [ket, Pi.smul_apply, smul_eq_mul, star_mul']
    have hu : (u : ℂ) * star (u : ℂ) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
    calc (u : ℂ) * v i * (star (u : ℂ) * star (v j)) = ((u : ℂ) * star (u : ℂ)) * (v i * star (v j)) := by ring
      _ = v i * star (v j) := by rw [hu, one_mul]
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [ket, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
    have h2 := congrArg Complex.re this
    norm_num at h2

end APFPaper5.TheJoinToTheFarEnd
