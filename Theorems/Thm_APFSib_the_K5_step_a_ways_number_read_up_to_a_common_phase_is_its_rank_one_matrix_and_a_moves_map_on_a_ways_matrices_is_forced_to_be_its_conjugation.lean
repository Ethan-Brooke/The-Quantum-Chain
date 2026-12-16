/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-15; not gated, not reviewed)
name: APFSib_the_K5_step_a_ways_number_read_up_to_a_common_phase_is_its_rank_one_matrix_and_a_moves_map_on_a_ways_matrices_is_forced_to_be_its_conjugation
title: The K5 step: a way's number read up to a common phase is its rank-one matrix, and a move's map on a way's
 matrices is forced to be its conjugation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-15 07:50 Pacific: "Start with one and get as far as you can on all open items",
 item two of Sib's list of 07:46: the open step toward K5 left by rows 1588 and 1589 (Sib's K5 target), to read the
 world's moves of a way as maps on a way's matrices.
status: PROVED (standard axioms).
statement: in words. A way's number is its two complex parts v; its rank-one matrix is v times v's conjugate
 (v v†).
 1. A common phase leaves the rank-one matrix as it was.
 2. Two numbers with one rank-one matrix differ by a common phase. So the rank-one matrix reads a way's number
    exactly up to a common phase: no more, no less.
 3. A move W of a way's number takes its rank-one matrix to the rank-one matrix of the moved number by the
    conjugation X ↦ W X W†.
 4. Two complex-linear maps of a way's matrices that agree on every rank-one matrix are one map: the rank-one
    matrices span. (Four suffice: those of (1, 0), (0, 1), (1, 1) and (1, i).)
 5. So a complex-linear map of a way's matrices does what a move W does on every number's rank-one matrix exactly
    when it is W's conjugation. Nothing is left to choose.
 6. The world's own moves of a way (row 1589, statement 1: the turn, the knock, a making's two sides) take a
    number's rank-one matrix to its moved number's rank-one matrix by the conjugations of row 1588's supplied
    moves.
 7. The maps the turn and the knock force on a way's matrices are exactly row 1588's supplied moves, and the map a
    making forces is exactly its outcome there.
 8. So row 1588's K5 target is met by the maps the world's moves of a way force on a way's matrices.
note: What is read, not shown: that what K5 is said of is a way's number up to a common phase, carried as its
 rank-one matrix, and sums of these (mixtures); statements 1 and 2 show the rank-one matrix is exactly the number
 up to a common phase, which is the K2 readout's equivalence as ruled (2026-12-09, a common phase is record-null).
 With that reading the conjugations of row 1588 are not chosen: statement 5 forces them. Rows 1569 and 1570 put the
 turn and the makings of a way at a place in the ring the grid's own words generate; that a word's map on the
 field at a place, read on one way's two headings, is the move's matrix here is row 1589's statement 1 and is not
 re-typed. Not shown: positivity beyond the supplied moves, any state's weight, the far end. Research packet, Closet;
 not a count change. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. Nothing here says a trace,
 a weight or a share is a probability.
-/
import Theorems.Thm_APFSib_a_K5_target_on_the_joint_is_met_by_the_supplied_moves_of_a_way_the_turn_keeps_the_trace_up_to_two_and_adding_the_transpose_breaks_clause_31

set_option autoImplicit false

namespace APFSib.TheKFiveStep

open APFOne.Choi APFSib.Place APFSib.KFiveTarget Matrix Complex APFPaper6.TurnRule3

/-- **1.** A common phase leaves a number's rank-one matrix as it was. -/
theorem a_common_phase_leaves_the_rank_one_matrix (c : ℂ) (hc : c * star c = 1) (v : Fin 2 → ℂ) :
    vecMulVec (c • v) (star (c • v)) = vecMulVec v (star v) := by
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_mul']
  linear_combination (v i * star (v j)) * hc

/-- **2.** Two numbers with one rank-one matrix differ by a common phase. -/
theorem the_rank_one_matrix_reads_a_number_up_to_a_common_phase (u v : Fin 2 → ℂ)
    (h : vecMulVec u (star u) = vecMulVec v (star v)) : ∃ c : ℂ, c * star c = 1 ∧ u = c • v := by
  have H : ∀ i j, u i * star (u j) = v i * star (v j) := fun i j => by
    have := congrFun (congrFun h i) j
    simpa only [vecMulVec_apply, Pi.star_apply] using this
  by_cases hv : v = 0
  · refine ⟨1, by simp, ?_⟩
    subst hv
    funext i
    have hi := H i i
    simp only [Pi.zero_apply, zero_mul] at hi
    have h2 : u i = 0 := by
      rcases mul_eq_zero.1 hi with h' | h'
      · exact h'
      · exact star_eq_zero.1 h'
    simp [h2]
  · obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hv (funext hc)
    have hvj : v j * star (v j) ≠ 0 := mul_ne_zero hj (star_ne_zero.2 hj)
    have huj : u j ≠ 0 := by
      intro h0
      apply hvj
      rw [← H j j, h0, zero_mul]
    have hsu : star (u j) ≠ 0 := star_ne_zero.2 huj
    have hsv : star (v j) ≠ 0 := star_ne_zero.2 hj
    refine ⟨u j / v j, ?_, ?_⟩
    · rw [star_div₀]
      field_simp
      linear_combination H j j
    · funext i
      have key : u i * v j = u j * v i := by
        apply mul_right_cancel₀ hsu
        linear_combination (v j) * H i j - (v i) * H j j
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination key

/-- **3.** A move's conjugation takes a number's rank-one matrix to the moved number's. -/
theorem a_moves_conjugation_on_a_rank_one_matrix (W : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    conjL W (vecMulVec v (star v)) = vecMulVec (W *ᵥ v) (star (W *ᵥ v)) := by
  show W * vecMulVec v (star v) * Wᴴ = vecMulVec (W *ᵥ v) (star (W *ᵥ v))
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

/-- The four rank-one matrices that span. -/
theorem the_corners_from_four_rank_one_matrices :
    (single 0 0 1 : Matrix (Fin 2) (Fin 2) ℂ) = vecMulVec ![1, 0] (star ![1, 0]) ∧
    (single 1 1 1 : Matrix (Fin 2) (Fin 2) ℂ) = vecMulVec ![0, 1] (star ![0, 1]) ∧
    (single 0 1 1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (1 / 2 : ℂ) • (vecMulVec ![1, 1] (star ![1, 1]) - vecMulVec ![1, 0] (star ![1, 0]) -
        vecMulVec ![0, 1] (star ![0, 1])) +
      (I / 2) • (vecMulVec ![1, I] (star ![1, I]) - vecMulVec ![1, 0] (star ![1, 0]) -
        vecMulVec ![0, 1] (star ![0, 1])) ∧
    (single 1 0 1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (1 / 2 : ℂ) • (vecMulVec ![1, 1] (star ![1, 1]) - vecMulVec ![1, 0] (star ![1, 0]) -
        vecMulVec ![0, 1] (star ![0, 1])) -
      (I / 2) • (vecMulVec ![1, I] (star ![1, I]) - vecMulVec ![1, 0] (star ![1, 0]) -
        vecMulVec ![0, 1] (star ![0, 1])) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
      single_apply] <;>
    simp <;> apply Complex.ext <;> simp <;> norm_num

/-- **4.** Two complex-linear maps of a way's matrices that agree on every rank-one matrix are one map. -/
theorem two_maps_that_agree_on_every_rank_one_matrix_are_one
    (Φ Ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ v : Fin 2 → ℂ, Φ (vecMulVec v (star v)) = Ψ (vecMulVec v (star v))) : Φ = Ψ := by
  obtain ⟨e00, e11, e01, e10⟩ := the_corners_from_four_rank_one_matrices
  have hs : ∀ i j : Fin 2, Φ (single i j 1) = Ψ (single i j 1) := by
    intro i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [e00, h]
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
      rw [e01]
      simp only [map_add, map_sub, map_smul, h]
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
      rw [e10]
      simp only [map_sub, map_smul, h]
    · simp only [Fin.isValue, Fin.mk_one]
      rw [e11, h]
  refine LinearMap.ext fun X => ?_
  rw [matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hX : (single i j (X i j) : Matrix (Fin 2) (Fin 2) ℂ) = X i j • single i j 1 := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [hX, map_smul, map_smul, hs]

/-- **5.** A complex-linear map of a way's matrices does what a move does on every number's rank-one matrix
exactly when it is the move's conjugation. -/
theorem a_moves_map_on_a_ways_matrices_is_forced_to_be_its_conjugation
    (W : Matrix (Fin 2) (Fin 2) ℂ) (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ v : Fin 2 → ℂ, Φ (vecMulVec v (star v)) = vecMulVec (W *ᵥ v) (star (W *ᵥ v))) ↔ Φ = conjL W := by
  constructor
  · intro h
    exact two_maps_that_agree_on_every_rank_one_matrix_are_one Φ (conjL W) fun v => by
      rw [h, a_moves_conjugation_on_a_rank_one_matrix]
  · rintro rfl v
    exact a_moves_conjugation_on_a_rank_one_matrix W v

/-- **6.** The world's own moves of a way, read on a number's rank-one matrix: the turn, a making and the knock
take it to the moved number's rank-one matrix by the conjugations of row 1588's supplied moves and outcomes. -/
theorem the_worlds_moves_of_a_way_on_its_rank_one_matrix (q : Num4) (s : Bool) :
    conjL relayM (vecMulVec (cpart q) (star (cpart q))) =
      vecMulVec (cpart (APFPaper6.MarkWorld.relay q)) (star (cpart (APFPaper6.MarkWorld.relay q))) ∧
    outcomes s (vecMulVec (cpart q) (star (cpart q))) =
      vecMulVec (cpart (APFPaper6.MarkWorld.partOn s q)) (star (cpart (APFPaper6.MarkWorld.partOn s q))) ∧
    conjL (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (vecMulVec (cpart q) (star (cpart q))) =
      vecMulVec (cpart ⟨-q.x, q.r, -q.z, q.y⟩) (star (cpart ⟨-q.x, q.r, -q.z, q.y⟩)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [a_moves_conjugation_on_a_rank_one_matrix, the_turns_matrix_is_the_relay_read_in_complex_numbers]
  · show conjL (sideM s) _ = _
    rw [a_moves_conjugation_on_a_rank_one_matrix, the_side_matrix_is_the_making_read_in_complex_numbers]
  · rw [a_moves_conjugation_on_a_rank_one_matrix, i_times_the_identity_is_the_knock_read_in_complex_numbers]

/-- **7.** The maps the turn and the knock force on a way's matrices are exactly row 1588's supplied moves, and
the map a making forces is exactly its outcome there. -/
theorem the_maps_the_ways_moves_force_are_the_supplied_moves_and_outcomes :
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ |
        ∃ W ∈ ({relayM, I • (1 : Matrix (Fin 2) (Fin 2) ℂ)} : Set (Matrix (Fin 2) (Fin 2) ℂ)),
          ∀ v : Fin 2 → ℂ, Φ (vecMulVec v (star v)) = vecMulVec (W *ᵥ v) (star (W *ᵥ v))} = wayMoves ∧
    ∀ (s : Bool) (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      (∀ v : Fin 2 → ℂ, Φ (vecMulVec v (star v)) = vecMulVec (sideM s *ᵥ v) (star (sideM s *ᵥ v))) ↔
        Φ = outcomes s := by
  refine ⟨?_, fun s Φ => a_moves_map_on_a_ways_matrices_is_forced_to_be_its_conjugation (sideM s) Φ⟩
  ext Φ
  simp only [Set.mem_ofPred_eq, wayMoves, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨W, hW, h⟩
    rcases hW with rfl | rfl
    · exact Or.inl ((a_moves_map_on_a_ways_matrices_is_forced_to_be_its_conjugation _ Φ).1 h)
    · exact Or.inr ((a_moves_map_on_a_ways_matrices_is_forced_to_be_its_conjugation _ Φ).1 h)
  · rintro (rfl | rfl)
    · exact ⟨relayM, Or.inl rfl, (a_moves_map_on_a_ways_matrices_is_forced_to_be_its_conjugation _ _).2 rfl⟩
    · exact ⟨_, Or.inr rfl, (a_moves_map_on_a_ways_matrices_is_forced_to_be_its_conjugation _ _).2 rfl⟩

/-- **8.** Row 1588's K5 target is met by the maps the world's moves of a way force on a way's matrices. -/
theorem the_K5_target_is_met_by_the_maps_the_ways_moves_force :
    K5Target {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ |
        ∃ W ∈ ({relayM, I • (1 : Matrix (Fin 2) (Fin 2) ℂ)} : Set (Matrix (Fin 2) (Fin 2) ℂ)),
          ∀ v : Fin 2 → ℂ, Φ (vecMulVec v (star v)) = vecMulVec (W *ᵥ v) (star (W *ᵥ v))} outcomes := by
  rw [the_maps_the_ways_moves_force_are_the_supplied_moves_and_outcomes.1]
  exact the_supplied_moves_of_a_way_meet_the_K5_target

end APFSib.TheKFiveStep
