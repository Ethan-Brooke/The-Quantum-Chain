/-
APF Foundation Ledger — theorem node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_a_K5_target_on_the_joint_is_met_by_the_supplied_moves_of_a_way_the_turn_keeps_the_trace_up_to_two_and_adding_the_transpose_breaks_clause_31
title: A K5 target on the joint is met by the supplied moves of a way; the turn keeps the trace up to two; adding
 the transpose breaks clause 31
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 11:39 Pacific, "do all of these" (Sib's list of 11:36, item 4: K5 and the far
 end, a target, M16). As the builder's B30 for K4 (rows 1567, 1568): a target to check or refute.
status: PROVED for the supplied matrices of a way; research row under record 196. Not an end; no end imports it.
statement: (1) The supplied matrices are the world's moves read in complex numbers: the turn's matrix sends a way's
 number to its relay, the matrix that keeps a side sends it to that side's part, and i times the identity sends it
 to its knock. (2) The Choi matrix tells maps of one way apart, and every matrix of the joint is the Choi matrix of
 one. (3) The turn keeps the trace up to two; the knock keeps it. (4) A making's two outcomes share out the trace.
 (5) The supplied moves and outcomes meet the K5 target. (6) Adding the transpose to any set of moves breaks clause
 31, though the transpose keeps the trace: the target is not met by every map. (7) A making's two side matrices
 are their own adjoints, each kept by doing it twice, and add to the identity: one measurement's effects, in the
 shape row 647 asks of the far end.
note: The target is met by supplied matrices, as B30's was. Whether the grid's own words act on a way by these
 conjugations is not shown here. The turn's factor two is the positive scale of call 37, named, not removed. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged. Nothing here says a trace, a weight or a share is
 a probability.
-/
import Definitions.Def_APFSib_AK5TargetOnTheJointTheChoiCornerFaithfulAndFullTheLocalIdentityExtensionTheMovesPositiveAtEveryReferenceAndTheTraceAccountedForTheSuppliedMovesOfAWay

set_option autoImplicit false

namespace APFSib.KFiveTarget

open APFOne.Choi APFSib.Place Matrix Complex APFPaper6.TurnRule3

/-- 1. The turn's matrix sends a way's number to its relay. -/
theorem the_turns_matrix_is_the_relay_read_in_complex_numbers (q : Num4) :
    relayM *ᵥ cpart q = cpart (APFPaper6.MarkWorld.relay q) := by
  funext i
  fin_cases i <;>
    simp [relayM, cpart, APFPaper6.MarkWorld.relay, mulVec, dotProduct, Fin.sum_univ_two] <;>
    apply Complex.ext <;> simp <;> ring

/-- 1. The matrix that keeps a side sends a way's number to that side's part. -/
theorem the_side_matrix_is_the_making_read_in_complex_numbers (s : Bool) (q : Num4) :
    sideM s *ᵥ cpart q = cpart (APFPaper6.MarkWorld.partOn s q) := by
  funext i
  cases s <;> fin_cases i <;>
    simp [sideM, ix, cpart, APFPaper6.MarkWorld.partOn, mulVec, dotProduct, single_apply] <;>
    exact Complex.ext (by simp) (by simp)

/-- 1. `i` times the identity sends a way's number to its knock: both parts turned a quarter. -/
theorem i_times_the_identity_is_the_knock_read_in_complex_numbers (q : Num4) :
    (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ cpart q = cpart ⟨-q.x, q.r, -q.z, q.y⟩ := by
  funext i
  fin_cases i <;> simp [cpart, mulVec, dotProduct, Fin.sum_univ_two] <;> apply Complex.ext <;> simp

/-- 2. Clause 29: the Choi matrix tells maps of one way apart, and every matrix of the joint is the Choi matrix of
one. -/
theorem the_corner_is_tensor_faithful_and_full :
    Function.Injective choiM ∧ Function.Surjective choiM := by
  refine ⟨fun Φ Ψ h => (a_map_of_one_way_is_fixed_by_its_Choi_matrix Φ Ψ).1 h, fun M => ?_⟩
  refine ⟨{ toFun := fun X => Matrix.of fun a b => ∑ c : Fin 2, ∑ d : Fin 2, M (a, c) (b, d) * X c d,
            map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro X Y; ext a b; simp [mul_add, Finset.sum_add_distrib]
  · intro c X; ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · ext ⟨a, c⟩ ⟨b, d⟩
    simp [choiM, single_apply, Fin.sum_univ_two]
    fin_cases c <;> fin_cases d <;> simp

theorem the_turns_matrix_undone_after_it_is_twice_the_identity : relayMᴴ * relayM = (2 : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [relayM, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf

theorem a_conjugations_trace (W X : Matrix (Fin 2) (Fin 2) ℂ) : trace (conjL W X) = trace (Wᴴ * W * X) := by
  show trace (W * X * Wᴴ) = _
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]

/-- 3. The turn keeps the trace up to two; the knock keeps it. -/
theorem the_turn_keeps_the_trace_up_to_two_and_the_knock_keeps_it (X : Matrix (Fin 2) (Fin 2) ℂ) :
    trace (conjL relayM X) = 2 * trace X ∧ trace (conjL (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) X) = trace X := by
  constructor
  · rw [a_conjugations_trace, the_turns_matrix_undone_after_it_is_twice_the_identity, smul_mul_assoc, one_mul,
      trace_smul, smul_eq_mul]
  · rw [a_conjugations_trace]
    have : (I • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * (I • 1) = 1 := by
      rw [conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, one_mul]
      simp [Complex.star_def]
    rw [this, one_mul]

/-- 4. A making's two outcomes share out the trace. -/
theorem a_makings_two_outcomes_share_out_the_trace (X : Matrix (Fin 2) (Fin 2) ℂ) :
    trace (outcomes true X) + trace (outcomes false X) = trace X := by
  simp only [outcomes, a_conjugations_trace]
  simp [sideM, ix, trace, Matrix.mul_apply, Fin.sum_univ_two, single_apply]

/-- 5. The supplied moves and outcomes meet the K5 target. -/
theorem the_supplied_moves_of_a_way_meet_the_K5_target : K5Target wayMoves outcomes := by
  refine ⟨the_corner_is_tensor_faithful_and_full,
    the_extension_acts_on_a_product_by_the_map_on_the_first_way_and_the_identity_on_the_reference, ⟨?_, ?_⟩,
    a_makings_two_outcomes_share_out_the_trace, ?_⟩
  · intro Φ hΦ κ _ _
    rcases hΦ with rfl | rfl <;> exact a_conjugation_is_positive_at_every_reference _ κ
  · intro s κ _ _
    exact a_conjugation_is_positive_at_every_reference _ κ
  · intro Φ hΦ
    rcases hΦ with rfl | rfl
    · exact ⟨2, by norm_num, fun X => by
        rw [(the_turn_keeps_the_trace_up_to_two_and_the_knock_keeps_it X).1]; norm_num⟩
    · exact ⟨1, one_pos, fun X => by
        rw [(the_turn_keeps_the_trace_up_to_two_and_the_knock_keeps_it X).2]; simp⟩

/-- 6. Adding the transpose to any set of moves breaks clause 31, though the transpose keeps the trace. -/
theorem adding_the_transpose_breaks_clause_31_though_it_keeps_the_trace
    (Ms : Set (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ))
    (outs : Bool → (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)) :
    ¬ K5Target (insert transL Ms) outs ∧ ∀ X : Matrix (Fin 2) (Fin 2) ℂ, trace (transL X) = trace X := by
  refine ⟨fun h => ?_, fun X => trace_transpose X⟩
  exact the_transpose_is_neither_positive_on_the_corner_nor_of_Kraus_form.1
    (h.2.2.1.1 transL (Set.mem_insert _ _) (Fin 2))

/-- 7. For the far end: a making's two side matrices are their own adjoints, each kept by doing it twice, and they
add to the identity. These are the effects of one measurement in the shape row 647 asks for; the states' weights
on them are not touched. -/
theorem a_makings_two_side_matrices_are_self_adjoint_idempotent_and_add_to_one :
    (∀ s : Bool, (sideM s)ᴴ = sideM s ∧ sideM s * sideM s = sideM s) ∧ sideM true + sideM false = 1 := by
  refine ⟨fun s => ⟨?_, ?_⟩, ?_⟩
  · ext i j; cases s <;> fin_cases i <;> fin_cases j <;> simp [sideM, ix, conjTranspose_apply]
  · ext i j; cases s <;> fin_cases i <;> fin_cases j <;>
      simp [sideM, ix, Matrix.mul_apply, single_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [sideM, ix]

end APFSib.KFiveTarget
