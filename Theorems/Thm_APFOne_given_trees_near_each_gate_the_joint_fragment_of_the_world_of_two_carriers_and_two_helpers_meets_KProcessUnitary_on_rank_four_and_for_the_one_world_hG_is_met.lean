/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 312, 2026-11-30; not gated, not reviewed)
name: APFOne_given_trees_near_each_gate_the_joint_fragment_of_the_world_of_two_carriers_and_two_helpers_meets_KProcessUnitary_on_rank_four_and_for_the_one_world_hG_is_met
title: Given trees near each gate, the joint fragment of the world of two carriers and two helpers meets
 KProcessUnitary on rank four, beside items (i) to (iv), (vi) and the state clause; and for the one world hG is met
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 12:23 Pacific: "proceed". This seat's MSG_297 (12:25): this pass
 takes KProcessUnitary for Sib's joint fragment. Sib's row 191 (APFSib.JointFrag, APFSib.JointFragThm: its
 representation's fields, joint_effects_pos, joint_meas_sum, joint_weight_trace), row 188 (rhoJ_kmixAct,
 carrierKF_sum_one, carrierKF_sum_one_corners, gf_carrierKF), row 181 (shares_of_gform4, ct_eq4), row 190 (diag_re,
 the state clause) and row 176 (jstates_density); this seat's pass 311 (row 193,
 every_unitary_on_rank_four_is_approached) and pass 310 (row 192, hG for the one world).
status: PROVED, given the gate hypotheses named in the statement; they are not discharged here.
statement: in words.
 1. (density_entry_le) Every entry of a density matrix, of any size, has size at most one.
 2. (conj_corners, kraus_reindex) The joint's Kraus family, the carriers' maps reindexed by corners, conjugates a
    matrix as the carriers' channel conjugates the same matrix read on the carriers' corners.
 3. (rhoJ_near_unitary) Given hG and trees near each gate where Inv holds, with Inv s0: for every unitary Q on Fin 4
    and every ε > 0 there is a tree from s0 whose act on every mixture of joints has a matrix ε-near Q rhoJ σ ct Q.
 4. (the_joint_fragment_meets_process_saturation) So the joint fragment at s0 has a sound representation of rank
    four, built as row 191 builds it, with ProcessRep, the state clause and KProcessUnitary.
 5. (for_the_one_world_the_joint_fragment_meets_process_saturation) For pass 305's sem, the one world's four raw
    instruments, hG is met (row 192), so 4 holds there given only the gate trees.
note: The gate trees are the one world's near-slot work (Sib); Inv is where they may go, and row 182 bounds it. The
 effect and measurement clauses of the closure reading on the joint are Sib's and are not claimed here. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_trees_near_each_gate_from_every_start_of_the_helpers_give_for_every_unitary_on_the_two_carriers_a_tree_whose_carriers_channel_is_near_it_on_every_matrix_unit
import Theorems.Thm_APFSib_the_joint_fragment_of_the_world_of_two_carriers_and_two_helpers_has_a_sound_representation_of_rank_four_with_item_vi_and_the_state_clause
import Theorems.Thm_APFOne_a_runs_frame_is_a_scalar_times_a_unitary_so_its_two_entries_have_one_size_and_the_one_worlds_branch_maps_are_rational_sized_scalars_times_gaussian_matrices

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm APFSib.JointBridge APFSib.JointFrag
  APFSib.TwoPairs APFSib.CZResource APFOne.Chain APFOne.ChainThm

namespace APFOne.JointUnitaryThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

theorem density_entry_le {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (h : APFTarget.Density ρ) (a b : Fin n) :
    ‖ρ a b‖ ≤ 1 := by
  obtain ⟨hP, htr⟩ := h
  have hd : ∀ i, (ρ i i).im = 0 ∧ 0 ≤ (ρ i i).re := fun i => APFSib.JointStates.diag_re ρ hP i
  have hsum : ∑ i, (ρ i i).re = 1 := by
    have := congrArg Complex.re htr
    simpa [APFTarget.tr, Complex.re_sum] using this
  have hle : ∀ i, (ρ i i).re ≤ 1 := by
    intro i
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => (hd j).2) (Finset.mem_univ i)
  by_cases hab : a = b
  · subst hab
    have e : ρ a a = ((ρ a a).re : ℂ) := Complex.ext rfl (by simp [(hd a).1])
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd a).2]
    exact hle a
  · set m := ρ a b with hm
    have hba : ρ b a = star m := hP.1 a b
    set v : Fin n → ℂ := fun i => if i = a then 1 else if i = b then -star m else 0 with hv
    have hq := hP.2 v
    have row : ∀ i, ∑ j, star (v i) * ρ i j * v j =
        star (v i) * ρ i a * 1 + star (v i) * ρ i b * (-star m) := by
      intro i
      rw [Fintype.sum_eq_add a b hab (fun x hx => by simp [hv, hx.1, hx.2])]
      simp [hv, Ne.symm hab]
    simp only [row] at hq
    rw [Fintype.sum_eq_add a b hab (fun x hx => by simp [hv, hx.1, hx.2])] at hq
    simp only [hv, if_true, if_neg (Ne.symm hab), star_one, one_mul, mul_one, star_neg, star_star] at hq
    rw [← hm, hba] at hq
    have hn : (m * star m) = ((Complex.normSq m : ℝ) : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
    have hn' : (star m * m) = ((Complex.normSq m : ℝ) : ℂ) := by rw [mul_comm, hn]
    have key : (ρ a a).re - 2 * Complex.normSq m + Complex.normSq m * (ρ b b).re ≥ 0 := by
      have e : ρ a a + m * -star m + (-m * star m + -m * ρ b b * -star m) =
          ρ a a - 2 * ((Complex.normSq m : ℝ) : ℂ) + ((Complex.normSq m : ℝ) : ℂ) * ρ b b := by
        rw [← hn]; ring
      rw [e] at hq
      simpa [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hq
    have h1 := hle b
    have h2 := Complex.normSq_nonneg m
    have h3 : Complex.normSq m ≤ 1 := by nlinarith [hle a]
    rw [Complex.normSq_eq_norm_sq] at h3
    nlinarith [norm_nonneg m]

section TheJoint

variable {S : Type} {A : S → Type}

theorem conj_corners (K ρ : M4) :
    K.submatrix corners.symm corners.symm * ρ.submatrix corners.symm corners.symm *
      (K.submatrix corners.symm corners.symm)ᴴ = (K * ρ * Kᴴ).submatrix corners.symm corners.symm := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

theorem kraus_reindex (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) {s0 : Fin 4 → S}
    (t : TreeM (JAct4 A meets) (jsem4 sem meets) s0) (ρ' : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ q, (APFSib.ResJoint.carrierKF t q).submatrix corners.symm corners.symm * ρ' *
      ((APFSib.ResJoint.carrierKF t q).submatrix corners.symm corners.symm)ᴴ =
    (∑ x, carrierK4 t x * ρ'.submatrix corners corners * (carrierK4 t x)ᴴ).submatrix corners.symm corners.symm := by
  have hρ : ρ' = (ρ'.submatrix corners corners).submatrix corners.symm corners.symm := by
    ext k l
    simp
  conv_lhs => rw [hρ]
  simp only [conj_corners]
  have hs : ∀ (X : Fin (leafNM t * 4) → M4), ∑ q, (X q).submatrix corners.symm corners.symm =
      (∑ q, X q).submatrix corners.symm corners.symm := by
    intro X
    ext k l
    simp only [Matrix.sum_apply, Matrix.submatrix_apply]
  rw [hs]
  congr 1
  exact Fintype.sum_equiv (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) corners.symm)) _ _
    (fun q => rfl)

theorem rhoJ_near_unitary (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (hG : ∀ s (a : A s) j, ∃ (lam : ℂ) (r : ℚ) (G : Matrix (Fin 2) (Fin 2) ℂ), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (sem s a).K j = lam • G)
    (Inv : (Fin 4 → S) → Prop)
    (hleft : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron V 1))
    (hright : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron 1 V))
    (hcz : ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s, ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t czM)
    (Q' : Matrix (Fin 4) (Fin 4) ℂ) (hQ' : APFTarget.ct Q' * Q' = 1) (ε : ℝ) (hε : 0 < ε) (s0 : Fin 4 → S)
    (h0 : Inv s0) :
    ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, ∀ σ : JMix,
      APFTarget.Near ε (rhoJ (APFSib.ResJoint.kmixAct (APFSib.ResJoint.carrierKF t) σ))
        (Q' * rhoJ σ * APFTarget.ct Q') := by
  have hct : ∀ {a b : Type} (M : Matrix a b ℂ), APFTarget.ct M = Mᴴ := fun M => by ext i j; rfl
  have hQ : APFTarget.ct (Q'.submatrix corners corners) * Q'.submatrix corners corners = 1 := by
    rw [hct, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ← hct, hQ', Matrix.submatrix_one_equiv]
  obtain ⟨t, -, ht⟩ := every_unitary_on_rank_four_is_approached sem meets Inv hleft hright hcz
    (Q'.submatrix corners corners) hQ (ε / 32) (by positivity) s0 h0
  refine ⟨t, fun σ => ?_⟩
  rw [APFSib.ResJointThm.rhoJ_kmixAct (APFSib.ResJoint.carrierKF t)
    (APFSib.ResJointThm.carrierKF_sum_one sem meets t) σ
    (fun v hv q => APFSib.MeetWorldThm.shares_of_gform4 _ (APFSib.ResJointThm.gf_carrierKF sem meets hG t q) v hv),
    kraus_reindex]
  have hQe : Q' * rhoJ σ * APFTarget.ct Q' = ((Q'.submatrix corners corners) * (rhoJ σ).submatrix corners corners *
      APFTarget.ct (Q'.submatrix corners corners)).submatrix corners.symm corners.symm := by
    rw [hct, hct, ← conj_corners]
    simp [Matrix.submatrix_submatrix]
  rw [hQe]
  intro k l
  have hb := ht ((rhoJ σ).submatrix corners corners) (corners.symm k) (corners.symm l)
  have hd : ∑ a, ∑ b, ‖((rhoJ σ).submatrix corners corners) a b‖ ≤ 16 := by
    calc ∑ a, ∑ b, ‖((rhoJ σ).submatrix corners corners) a b‖ ≤ ∑ _a : Fin 2 × Fin 2, ∑ _b : Fin 2 × Fin 2, (1 : ℝ) :=
          Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ =>
            density_entry_le (rhoJ σ) (jstates_density σ) _ _))
      _ = 16 := by simp; norm_num
  have hlt : ‖(∑ q, carrierK4 t q * (rhoJ σ).submatrix corners corners * (carrierK4 t q)ᴴ -
      Q'.submatrix corners corners * (rhoJ σ).submatrix corners corners *
        APFTarget.ct (Q'.submatrix corners corners) : M4) (corners.symm k) (corners.symm l)‖ < ε := by
    nlinarith
  rw [Matrix.sub_apply] at hlt
  simp only [Matrix.submatrix_apply]
  exact ⟨(Complex.abs_re_le_norm _).trans_lt hlt, (Complex.abs_im_le_norm _).trans_lt hlt⟩

theorem the_joint_fragment_meets_process_saturation
    (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (hG : ∀ s (a : A s) j, ∃ (lam : ℂ) (r : ℚ) (G : Matrix (Fin 2) (Fin 2) ℂ), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (sem s a).K j = lam • G)
    (Inv : (Fin 4 → S) → Prop)
    (hleft : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron V 1))
    (hright : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron 1 V))
    (hcz : ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s, ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t czM)
    (s0 : Fin 4 → S) (h0 : Inv s0) :
    ∃ R : APFTarget.SoundRep (jointFragment sem meets s0), R.n = 4 ∧
      APFTarget.ProcessRep R (jointProcs sem meets s0) ∧
      (∀ ρ : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.Density ρ → ∀ ε : ℝ, 0 < ε →
        ∃ s, APFTarget.Near ε (R.ρ s) ρ) ∧
      APFTarget.KProcessUnitary R (jointProcs sem meets s0) := by
  refine ⟨{ n := 4
            ρ := rhoJ
            e := fun x => Matrix.of fun k l => jointEffOp x.1 x.2 (corners.symm k) (corners.symm l)
            effects_pos := APFSib.JointFragThm.joint_effects_pos sem meets s0
            states_density := jstates_density
            meas_sum := fun m => APFSib.JointFragThm.joint_meas_sum sem meets s0 m
            weight_trace := fun σ x => APFSib.JointFragThm.joint_weight_trace sem meets s0 σ x }, rfl, ?_, ?_, ?_⟩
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
  · intro Q hQ ε hε
    exact rhoJ_near_unitary sem meets hG Inv hleft hright hcz Q hQ ε hε s0 h0

end TheJoint

theorem for_the_one_world_the_joint_fragment_meets_process_saturation :
    ∃ sem : (s : APFSib.WorldInst.Sit) → Fin 4 → APFSib.Fragment.Inst APFSib.WorldInst.Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : APFSib.WorldInst.RawInst APFSib.WorldInst.Sit) =
        APFSib.WorldJoin.worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : APFSib.WorldInst.RawInst APFSib.WorldInst.Sit) =
        APFSib.WorldJoin.worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : APFSib.WorldInst.RawInst APFSib.WorldInst.Sit) =
        APFOne.QuarterRaw.quarterRaw s) ∧
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : APFSib.WorldInst.RawInst APFSib.WorldInst.Sit) =
        APFSib.WeakGadget.worldWeak s) ∧
      ∀ (meets : APFSib.WorldInst.Sit → APFSib.WorldInst.Sit → Bool)
        (Inv : (Fin 4 → APFSib.WorldInst.Sit) → Prop),
      (∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s, Inv s →
        ∃ t : TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s,
          ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron V 1)) →
      (∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s, Inv s →
        ∃ t : TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s,
          ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron 1 V)) →
      (∀ δ : ℝ, 0 < δ → ∀ s, Inv s →
        ∃ t : TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s,
          ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t czM) →
      ∀ s0, Inv s0 →
        ∃ R : APFTarget.SoundRep (jointFragment sem meets s0), R.n = 4 ∧
          APFTarget.ProcessRep R (jointProcs sem meets s0) ∧
          (∀ ρ : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.Density ρ → ∀ ε : ℝ, 0 < ε →
            ∃ s, APFTarget.Near ε (R.ρ s) ρ) ∧
          APFTarget.KProcessUnitary R (jointProcs sem meets s0) := by
  obtain ⟨sem, h0, h1, h2, h3, hG⟩ :=
    APFOne.FrameThm.the_one_worlds_branch_maps_are_rational_sized_scalars_times_gaussian_matrices
  exact ⟨sem, h0, h1, h2, h3, fun meets Inv hl hr hc s0 hs0 =>
    the_joint_fragment_meets_process_saturation sem meets hG Inv hl hr hc s0 hs0⟩

end APFOne.JointUnitaryThm
