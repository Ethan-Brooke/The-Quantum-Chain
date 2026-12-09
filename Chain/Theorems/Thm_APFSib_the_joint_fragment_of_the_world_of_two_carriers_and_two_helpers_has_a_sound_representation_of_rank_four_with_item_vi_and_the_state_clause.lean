/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_the_joint_fragment_of_the_world_of_two_carriers_and_two_helpers_has_a_sound_representation_of_rank_four_with_item_vi_and_the_state_clause
title: The joint fragment of the world of two carriers and two helpers has a sound representation of rank four, with
 item (vi) and the state clause
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 11:48 Pacific: "computer is back, proceed". This seat's plan of 11:09; its item (vi)
 on rank four (11:09) and the state clause on rank four (11:35); row 185's carriers' maps summing to one.
status: THEOREMS, for any rule of meeting; item (vi) given hG, row 181's hypothesis.
statement:
 1. form_selected, selected_herm, selected_compl, selected_pos, selected_posContraction: a sum of adjoint-times-maps
    over a selected set, read on the corners in row, is a positive contraction where the whole family sums to one.
 2. trace_rhoJ: the real part of the trace of a mixture's matrix times a matrix is the mixture's weighed forms.
 3. joint_effects_pos, joint_meas_sum, joint_weight_trace: items (i), (iii) and (iv) for the joint fragment.
 4. the_joint_fragment_has_a_sound_representation_of_rank_four_with_item_vi_and_the_state_clause: a SoundRep of rank
    four with matrix rhoJ; given hG, ProcessRep for jointProcs; and every density of rank four approached by its
    states.
note: The effect and measurement clauses of the closure reading are not typed here: they wait on U2 in
 KProcessUnitary's form on rank four (the builder's). Product effects alone cannot meet them (NOTE of 11:09, on
 paper). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheJointFragmentOfTheWorldOfTwoCarriersAndTwoHelpersTreesOnTheJointWithLeavesReadYesOrLabelledTheirMatricesAndTheWorldsWeight
import Theorems.Thm_APFSib_with_its_slots_exact_the_CZ_resource_tree_acts_on_the_two_carriers_as_CZ_with_a_weight_p_and_otherwise_leaves_them_as_they_were
import Theorems.Thm_APFSib_two_pairs_side_by_side_each_a_carrier_with_its_own_partner_have_a_composite_representation_with_a_unitary_isometry_whose_parts_meet_the_closure_reading
import Theorems.Thm_APFSib_every_density_of_rank_four_is_approached_by_the_matrix_of_a_mixture_of_joints_by_peeling_its_gaussian_rational_neighbour_into_rational_multiples_of_pure_joints
import Theorems.Thm_APFSib_every_process_tree_of_the_world_of_two_carriers_and_two_helpers_acts_on_the_two_carriers_joint_through_its_carriers_maps_item_vi_on_rank_four

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm APFSib.JointBridge APFSib.JointFrag
  APFSib.TwoPairs

namespace APFSib.JointFragThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

section Forms

theorem form_selected {ι : Type} [Fintype ι] (K : ι → M4) (sel : ι → Bool) (X : Fin 2 × Fin 2 → ℂ) :
    (star X ⬝ᵥ ((∑ q, if sel q then (K q)ᴴ * K q else 0) *ᵥ X)).re =
      ∑ q, if sel q then ∑ c, Complex.normSq ((K q *ᵥ X) c) else 0 := by
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  by_cases h : sel q
  · simp only [h, if_true]
    have e := form_mulVec 1 (K q) X
    rw [Matrix.mul_one] at e
    rw [← e, form_one_re]
  · simp only [h, Bool.false_eq_true, if_false, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re]

theorem selected_herm {ι : Type} [Fintype ι] (K : ι → M4) (sel : ι → Bool) :
    (∑ q, if sel q then (K q)ᴴ * K q else 0)ᴴ = ∑ q, if sel q then (K q)ᴴ * K q else 0 := by
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  by_cases h : sel q
  · simp only [h, if_true, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · simp only [h, Bool.false_eq_true, if_false, Matrix.conjTranspose_zero]

theorem selected_compl {ι : Type} [Fintype ι] (K : ι → M4) (hK : ∑ q, (K q)ᴴ * K q = 1) (sel : ι → Bool) :
    1 - (∑ q, if sel q then (K q)ᴴ * K q else 0) = ∑ q, if !sel q then (K q)ᴴ * K q else 0 := by
  rw [← hK, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  cases sel q <;> simp

/-- The matrix on the four corners in row of a selected sum of adjoint-times-maps is positive. -/
theorem selected_pos {ι : Type} [Fintype ι] (K : ι → M4) (sel : ι → Bool) :
    APFTarget.Pos (Matrix.of fun k l =>
      (∑ q, if sel q then (K q)ᴴ * K q else 0) (corners.symm k) (corners.symm l)) := by
  refine ⟨fun k l => ?_, fun v => ?_⟩
  · simp only [Matrix.of_apply]
    have h := congrFun (congrFun (selected_herm K sel) (corners.symm l)) (corners.symm k)
    rw [Matrix.conjTranspose_apply] at h
    exact h.symm
  · simp only [Matrix.of_apply]
    rw [form_corners, form_selected]
    exact Finset.sum_nonneg (fun q _ => by
      split_ifs
      · exact Finset.sum_nonneg (fun c _ => Complex.normSq_nonneg _)
      · exact le_refl 0)

theorem selected_posContraction {ι : Type} [Fintype ι] (K : ι → M4) (hK : ∑ q, (K q)ᴴ * K q = 1)
    (sel : ι → Bool) :
    APFTarget.PosContraction (Matrix.of fun k l =>
      (∑ q, if sel q then (K q)ᴴ * K q else 0) (corners.symm k) (corners.symm l)) := by
  refine ⟨selected_pos K sel, ?_⟩
  have e : (1 : Matrix (Fin 4) (Fin 4) ℂ) - Matrix.of (fun k l =>
      (∑ q, if sel q then (K q)ᴴ * K q else 0) (corners.symm k) (corners.symm l)) =
      Matrix.of fun k l => (∑ q, if !sel q then (K q)ᴴ * K q else 0) (corners.symm k) (corners.symm l) := by
    ext k l
    rw [Matrix.sub_apply, Matrix.of_apply, Matrix.of_apply, APFSib.TwoPairs.one_corners, ← Matrix.sub_apply,
      selected_compl K hK]
  rw [e]
  exact selected_pos K (fun q => !sel q)

/-- The real part of the trace of a mixture's matrix times a matrix read on the corners in row is the mixture's
weighed forms. -/
theorem trace_rhoJ (σ : JMix) (M : M4) :
    (APFTarget.tr (rhoJ σ * Matrix.of fun k l => M (corners.symm k) (corners.symm l))).re =
      ∑ i, ((σ.2.1 i).1 : ℝ) * ((star (APFSib.Place.toC (σ.2.1 i).2) ⬝ᵥ
        (M *ᵥ APFSib.Place.toC (σ.2.1 i).2)).re / (jweight (σ.2.1 i).2 : ℝ)) := by
  have hf : ∀ i, ∑ k, ∑ l, jvec (σ.2.1 i).2 k * star (jvec (σ.2.1 i).2 l) * M (corners.symm l) (corners.symm k) =
      star (APFSib.Place.toC (σ.2.1 i).2) ⬝ᵥ (M *ᵥ APFSib.Place.toC (σ.2.1 i).2) := fun i => by
    rw [Finset.sum_comm]
    have h := form_corners M (jvec (σ.2.1 i).2)
    have hv : (fun c => jvec (σ.2.1 i).2 (corners c)) = APFSib.Place.toC (σ.2.1 i).2 := by
      funext c; simp only [jvec, Equiv.symm_apply_apply]
    rw [hv] at h
    rw [← h]
    refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ => ?_))
    ring
  unfold APFTarget.tr
  simp only [Matrix.mul_apply, rhoJ, Finset.sum_mul, Matrix.of_apply]
  rw [Finset.sum_comm]
  have sum3 : ∀ f : Fin 4 → Fin 4 → Fin σ.1 → ℂ, ∑ y, ∑ x, ∑ i, f y x i = ∑ i, ∑ x, ∑ y, f y x i := by
    intro f
    calc ∑ y, ∑ x, ∑ i, f y x i = ∑ y, ∑ i, ∑ x, f y x i :=
          Finset.sum_congr rfl (fun y _ => Finset.sum_comm)
      _ = ∑ i, ∑ y, ∑ x, f y x i := Finset.sum_comm
      _ = ∑ i, ∑ x, ∑ y, f y x i := Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  rw [sum3]
  have h4 : ∀ i, ∑ k, ∑ l, ((((σ.2.1 i).1 : ℝ) / (jweight (σ.2.1 i).2 : ℝ) : ℝ) : ℂ) *
      ketN (jvec (σ.2.1 i).2) k l * M (corners.symm l) (corners.symm k) =
      ((((σ.2.1 i).1 : ℝ) / (jweight (σ.2.1 i).2 : ℝ) : ℝ) : ℂ) *
        (star (APFSib.Place.toC (σ.2.1 i).2) ⬝ᵥ (M *ᵥ APFSib.Place.toC (σ.2.1 i).2)) := fun i => by
    rw [← hf i, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp only [ketN]
    ring
  rw [Finset.sum_congr rfl (fun i _ => h4 i), Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.re_ofReal_mul]
  ring

end Forms

section Rep

variable {S : Type} {A : S → Type}

theorem joint_effects_pos (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (s0 : Fin 4 → S)
    (x : (jointFragment sem meets s0).Ef) :
    APFTarget.PosContraction (Matrix.of fun k l => jointEffOp x.1 x.2 (corners.symm k) (corners.symm l)) :=
  selected_posContraction (carrierK4 x.1) (carriers_sum_one sem meets x.1) (fun q => x.2 q.1)

theorem joint_meas_sum (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (s0 : Fin 4 → S)
    (m : (jointFragment sem meets s0).Ms) :
    ∑ o : Fin m.1, (Matrix.of fun k l => jointEffOp m.2.1 (fun l => decide (m.2.2 l = o))
      (corners.symm k) (corners.symm l)) = 1 := by
  have h : ∑ o : Fin m.1, jointEffOp m.2.1 (fun l => decide (m.2.2 l = o)) = 1 := by
    rw [← carriers_sum_one sem meets m.2.1]
    unfold jointEffOp
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.sum_eq_single (m.2.2 q.1)]
    · rw [if_pos (decide_eq_true rfl)]
      rfl
    · intro o _ ho
      simp only [decide_eq_true_eq]
      rw [if_neg (Ne.symm ho)]
    · intro hx; exact absurd (Finset.mem_univ _) hx
  ext k l
  rw [APFSib.TwoPairs.one_corners, ← h]
  simp only [Matrix.sum_apply, Matrix.of_apply]

theorem joint_weight_trace (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (s0 : Fin 4 → S) (σ : JMix)
    (x : (jointFragment sem meets s0).Ef) :
    APFSib.JointFrag.jointWeight σ x = (APFTarget.tr (rhoJ σ * Matrix.of fun k l =>
      jointEffOp x.1 x.2 (corners.symm k) (corners.symm l))).re := by
  rw [trace_rhoJ]
  unfold APFSib.JointFrag.jointWeight jointEffOp
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [form_selected (carrierK4 x.1) (fun q => x.2 q.1)]

/-- **The joint fragment of the world of two carriers and two helpers has a sound representation of rank four**
(items (i) to (iv)): its effects' matrices are positive contractions, its states are density matrices, its
measurements' matrices sum to one, and the world's weight is the real part of the trace. Given hG, its processes act
through Kraus families summing to one (item (vi)); and its state clause of the closure reading holds. -/
theorem the_joint_fragment_has_a_sound_representation_of_rank_four_with_item_vi_and_the_state_clause
    (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (s0 : Fin 4 → S)
    (hG : ∀ s (a : A s) j, ∃ (lam : ℂ) (r : ℚ) (G : Matrix (Fin 2) (Fin 2) ℂ), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (sem s a).K j = lam • G) :
    ∃ R : APFTarget.SoundRep (jointFragment sem meets s0), R.n = 4 ∧
      APFTarget.ProcessRep R (jointProcs sem meets s0) ∧
      ∀ ρ : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.Density ρ → ∀ ε : ℝ, 0 < ε → ∃ s, APFTarget.Near ε (R.ρ s) ρ := by
  refine ⟨{ n := 4
            ρ := rhoJ
            e := fun x => Matrix.of fun k l => jointEffOp x.1 x.2 (corners.symm k) (corners.symm l)
            effects_pos := joint_effects_pos sem meets s0
            states_density := jstates_density
            meas_sum := fun m => joint_meas_sum sem meets s0 m
            weight_trace := fun σ x => joint_weight_trace sem meets s0 σ x }, rfl, ?_, ?_⟩
  · intro t
    refine ⟨leafNM t * 4, fun q => (APFSib.ResJoint.carrierKF t q).submatrix corners.symm corners.symm, ?_,
      fun σ => ?_⟩
    · simp only [APFSib.MeetWorldThm.ct_eq4]
      exact APFSib.ResJointThm.carrierKF_sum_one_corners sem meets t
    · simp only [APFSib.MeetWorldThm.ct_eq4]
      exact APFSib.ResJointThm.rhoJ_kmixAct (APFSib.ResJoint.carrierKF t)
        (APFSib.ResJointThm.carrierKF_sum_one sem meets t) σ
        (fun v hv q => APFSib.MeetWorldThm.shares_of_gform4 _ (APFSib.ResJointThm.gf_carrierKF sem meets hG t q) v hv)
  · exact fun ρ hρ ε hε =>
      APFSib.JointStates.every_density_of_rank_four_is_approached_by_the_matrix_of_a_mixture_of_joints ρ hρ ε hε

end Rep

end APFSib.JointFragThm
