/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_the_joint_fragment_of_the_world_whose_meetings_are_held_has_a_sound_representation_of_rank_four_and_where_the_carriers_meet_meets_KProcessUnitary_with_no_CZ_tree
title: The joint fragment of the world whose meetings are held or read has a sound representation of rank four; and
 where the carriers meet, it meets KProcessUnitary with no CZ tree asked for
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 16:53 Pacific: "proceed as advised" (RULING of 16:54); 17:30: "OK, good proceed. Let's
 get after it goes as far as you can." This seat's held world (APFSib.HoldWorldThm, filed 17:48) and its joint
 fragment of row 185's world (APFSib.JointFragThm, rows 189 to 191). The builder's KProcessUnitary on the joint
 (APFOne.JointUnitaryThm, row 194: density_entry_le, conj_corners) and chaining (APFOne.ChainThm: near_rho, sw_half,
 ct_eq), cited and left as filed; his rhoJ_near_unitary and the_joint_fragment_meets_process_saturation are followed
 here for the held world.
status: THEOREMS, on the SUPPLIED world of the Def.
statement:
 1. jointH_effects_pos, jointH_meas_sum, jointH_weight_trace: items (i), (iii) and (iv) for the joint fragment of the
    held world.
 2. carriersH_channel, every_unitary_on_rank_four_is_approached_on_the_carriers_where_they_meet: the carriers'
    channel near every unitary on every input, given one-carrier trees ending where the carriers meet.
 3. kraus_reindexH, rhoJ_near_unitaryH: on mixtures of joints.
 4. the_joint_fragment_of_the_held_world_meets_process_saturation: a sound representation of rank four with item
    (vi), the state clause and KProcessUnitary, where Inv holds only where the carriers meet and the one-carrier gate
    trees end there. No CZ tree is asked for.
note: That the one world has one-carrier gate trees ending where its carriers meet is not shown here. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheJointFragmentOfTheWorldWhoseMeetingsAreHeldOrReadTreesOnTheJointWithLeavesReadYesOrLabelledAndTheWorldsWeight
import Theorems.Thm_APFSib_the_held_meeting_is_a_hold_that_keeps_every_reading_is_CZ_after_two_quarter_turns_makes_a_flat_resource_from_two_flat_helpers_and_where_the_carriers_meet_needs_no_CZ_tree
import Theorems.Thm_APFOne_given_trees_near_each_gate_the_joint_fragment_of_the_world_of_two_carriers_and_two_helpers_meets_KProcessUnitary_on_rank_four_and_for_the_one_world_hG_is_met

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm APFSib.JointBridge APFSib.TwoPairs
  APFSib.CZResource APFOne.Chain APFOne.ChainThm APFSib.HoldWorld APFSib.HoldWorldThm APFSib.JointFragH

namespace APFSib.JointFragHThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

variable {S : Type} {A : S → Type}

theorem jointH_effects_pos (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (s0 : Fin 4 → S)
    (x : (jointFragmentH sem meets s0).Ef) :
    APFTarget.PosContraction (Matrix.of fun k l => jointEffOpH x.1 x.2 (corners.symm k) (corners.symm l)) :=
  APFSib.JointFragThm.selected_posContraction (carrierK4H x.1) (carriersH_sum_one sem meets x.1)
    (fun q => x.2 q.1)

theorem jointH_meas_sum (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (s0 : Fin 4 → S)
    (m : (jointFragmentH sem meets s0).Ms) :
    ∑ o : Fin m.1, (Matrix.of fun k l => jointEffOpH m.2.1 (fun l => decide (m.2.2 l = o))
      (corners.symm k) (corners.symm l)) = 1 := by
  have h : ∑ o : Fin m.1, jointEffOpH m.2.1 (fun l => decide (m.2.2 l = o)) = 1 := by
    rw [← carriersH_sum_one sem meets m.2.1]
    unfold jointEffOpH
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

theorem jointH_weight_trace (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (s0 : Fin 4 → S) (σ : JMix)
    (x : (jointFragmentH sem meets s0).Ef) :
    jointWeightH σ x = (APFTarget.tr (rhoJ σ * Matrix.of fun k l =>
      jointEffOpH x.1 x.2 (corners.symm k) (corners.symm l))).re := by
  rw [APFSib.JointFragThm.trace_rhoJ]
  unfold jointWeightH jointEffOpH
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [APFSib.JointFragThm.form_selected (carrierK4H x.1) (fun q => x.2 q.1)]

theorem carriersH_channel (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) {s0 : Fin 4 → S}
    (t : TreeM (JAct4H A meets) (jsem4H sem meets) s0) (ρ : M4) :
    ∑ q, carrierK4H t q * ρ * (carrierK4H t q)ᴴ = chanW t (fun _ => 1 / 2) ρ := rfl

theorem every_unitary_on_rank_four_is_approached_on_the_carriers_where_they_meet
    (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (Inv : (Fin 4 → S) → Prop)
    (hmeet : ∀ s, Inv s → meets (s 0) (s 1) = true)
    (hleft : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4H A meets) (jsem4H sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron V 1))
    (hright : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4H A meets) (jsem4H sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron 1 V))
    (Q : M4) (hQ : APFTarget.ct Q * Q = 1) (ε : ℝ) (hε : 0 < ε) (s0 : Fin 4 → S) (h0 : Inv s0) :
    ∃ t : TreeM (JAct4H A meets) (jsem4H sem meets) s0,
      ∀ (ρ : M4) (i i' : Fin 2 × Fin 2),
        ‖(∑ q, carrierK4H t q * ρ * (carrierK4H t q)ᴴ - Q * ρ * APFTarget.ct Q : M4) i i'‖ ≤
          ε * ∑ a, ∑ b, ‖ρ a b‖ := by
  rw [ct_eq] at hQ ⊢
  obtain ⟨t, _, _, hn⟩ := every_unitary_on_rank_four_is_approached_where_the_carriers_meet sem meets Inv hmeet
    hleft hright Q hQ (ε / 8) (by positivity) s0 h0
  have hδ : (0 : ℝ) ≤ ε / 8 := by positivity
  refine ⟨t, fun ρ i i' => ?_⟩
  have h := near_rho t Q (ε / 8) hδ hn (fun _ => 1 / 2) ρ i i'
  rw [sw_half, Complex.ofReal_one, one_smul, ← carriersH_channel] at h
  have hs : 0 ≤ ∑ a, ∑ b, ‖ρ a b‖ := Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => norm_nonneg _))
  nlinarith

theorem kraus_reindexH (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) {s0 : Fin 4 → S}
    (t : TreeM (JAct4H A meets) (jsem4H sem meets) s0) (ρ' : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ q, (carrierKH t q).submatrix corners.symm corners.symm * ρ' *
      ((carrierKH t q).submatrix corners.symm corners.symm)ᴴ =
    (∑ x, carrierK4H t x * ρ'.submatrix corners corners * (carrierK4H t x)ᴴ).submatrix corners.symm corners.symm := by
  have hρ : ρ' = (ρ'.submatrix corners corners).submatrix corners.symm corners.symm := by
    ext k l
    simp
  conv_lhs => rw [hρ]
  simp only [APFOne.JointUnitaryThm.conj_corners]
  have hs : ∀ (X : Fin (leafNM t * 4) → M4), ∑ q, (X q).submatrix corners.symm corners.symm =
      (∑ q, X q).submatrix corners.symm corners.symm := by
    intro X
    ext k l
    simp only [Matrix.sum_apply, Matrix.submatrix_apply]
  rw [hs]
  congr 1
  exact Fintype.sum_equiv (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) corners.symm)) _ _
    (fun q => rfl)

theorem rhoJ_near_unitaryH (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (hG : ∀ s (a : A s) j, ∃ (lam : ℂ) (r : ℚ) (G : Matrix (Fin 2) (Fin 2) ℂ), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (sem s a).K j = lam • G)
    (Inv : (Fin 4 → S) → Prop) (hmeet : ∀ s, Inv s → meets (s 0) (s 1) = true)
    (hleft : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4H A meets) (jsem4H sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron V 1))
    (hright : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4H A meets) (jsem4H sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron 1 V))
    (Q' : Matrix (Fin 4) (Fin 4) ℂ) (hQ' : APFTarget.ct Q' * Q' = 1) (ε : ℝ) (hε : 0 < ε) (s0 : Fin 4 → S)
    (h0 : Inv s0) :
    ∃ t : TreeM (JAct4H A meets) (jsem4H sem meets) s0, ∀ σ : JMix,
      APFTarget.Near ε (rhoJ (APFSib.ResJoint.kmixAct (carrierKH t) σ)) (Q' * rhoJ σ * APFTarget.ct Q') := by
  have hct : ∀ {a b : Type} (M : Matrix a b ℂ), APFTarget.ct M = Mᴴ := fun M => by ext i j; rfl
  have hQ : APFTarget.ct (Q'.submatrix corners corners) * Q'.submatrix corners corners = 1 := by
    rw [hct, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ← hct, hQ', Matrix.submatrix_one_equiv]
  obtain ⟨t, ht⟩ := every_unitary_on_rank_four_is_approached_on_the_carriers_where_they_meet sem meets Inv hmeet
    hleft hright (Q'.submatrix corners corners) hQ (ε / 32) (by positivity) s0 h0
  refine ⟨t, fun σ => ?_⟩
  rw [APFSib.ResJointThm.rhoJ_kmixAct (carrierKH t) (carrierKH_sum_one sem meets t) σ
    (fun v hv q => APFSib.MeetWorldThm.shares_of_gform4 _ (gf_carrierKH sem meets hG t q) v hv),
    kraus_reindexH]
  have hQe : Q' * rhoJ σ * APFTarget.ct Q' = ((Q'.submatrix corners corners) * (rhoJ σ).submatrix corners corners *
      APFTarget.ct (Q'.submatrix corners corners)).submatrix corners.symm corners.symm := by
    rw [hct, hct, ← APFOne.JointUnitaryThm.conj_corners]
    simp [Matrix.submatrix_submatrix]
  rw [hQe]
  intro k l
  have hb := ht ((rhoJ σ).submatrix corners corners) (corners.symm k) (corners.symm l)
  have hd : ∑ a, ∑ b, ‖((rhoJ σ).submatrix corners corners) a b‖ ≤ 16 := by
    calc ∑ a, ∑ b, ‖((rhoJ σ).submatrix corners corners) a b‖ ≤ ∑ _a : Fin 2 × Fin 2, ∑ _b : Fin 2 × Fin 2, (1 : ℝ) :=
          Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ =>
            APFOne.JointUnitaryThm.density_entry_le (rhoJ σ) (jstates_density σ) _ _))
      _ = 16 := by simp; norm_num
  have hlt : ‖(∑ q, carrierK4H t q * (rhoJ σ).submatrix corners corners * (carrierK4H t q)ᴴ -
      Q'.submatrix corners corners * (rhoJ σ).submatrix corners corners *
        APFTarget.ct (Q'.submatrix corners corners) : M4) (corners.symm k) (corners.symm l)‖ < ε := by
    nlinarith
  rw [Matrix.sub_apply] at hlt
  simp only [Matrix.submatrix_apply]
  exact ⟨(Complex.abs_re_le_norm _).trans_lt hlt, (Complex.abs_im_le_norm _).trans_lt hlt⟩

/-- **The joint fragment of the world whose meetings are held or read meets KProcessUnitary where the carriers
meet.** Where every branch map of the one world is a rational-sized scalar times a Gaussian matrix, let `Inv` hold
only where the two carriers meet, and let every one-carrier unitary be approached by trees with product leaves ending
where `Inv` holds. Then at every `s0` where `Inv` holds, the joint fragment has a sound representation of rank four,
with item (vi), the state clause and KProcessUnitary. No CZ tree is asked for: the held meeting gives CZ. -/
theorem the_joint_fragment_of_the_held_world_meets_process_saturation
    (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (hG : ∀ s (a : A s) j, ∃ (lam : ℂ) (r : ℚ) (G : Matrix (Fin 2) (Fin 2) ℂ), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (sem s a).K j = lam • G)
    (Inv : (Fin 4 → S) → Prop) (hmeet : ∀ s, Inv s → meets (s 0) (s 1) = true)
    (hleft : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4H A meets) (jsem4H sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron V 1))
    (hright : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4H A meets) (jsem4H sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron 1 V))
    (s0 : Fin 4 → S) (h0 : Inv s0) :
    ∃ R : APFTarget.SoundRep (jointFragmentH sem meets s0), R.n = 4 ∧
      APFTarget.ProcessRep R (jointProcsH sem meets s0) ∧
      (∀ ρ : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.Density ρ → ∀ ε : ℝ, 0 < ε →
        ∃ s, APFTarget.Near ε (R.ρ s) ρ) ∧
      APFTarget.KProcessUnitary R (jointProcsH sem meets s0) := by
  refine ⟨{ n := 4
            ρ := rhoJ
            e := fun x => Matrix.of fun k l => jointEffOpH x.1 x.2 (corners.symm k) (corners.symm l)
            effects_pos := jointH_effects_pos sem meets s0
            states_density := jstates_density
            meas_sum := fun m => jointH_meas_sum sem meets s0 m
            weight_trace := fun σ x => jointH_weight_trace sem meets s0 σ x }, rfl, ?_, ?_, ?_⟩
  · intro t
    refine ⟨leafNM t * 4, fun q => (carrierKH t q).submatrix corners.symm corners.symm, ?_, fun σ => ?_⟩
    · simp only [APFSib.MeetWorldThm.ct_eq4]
      exact carrierKH_sum_one_corners sem meets t
    · simp only [APFSib.MeetWorldThm.ct_eq4]
      exact APFSib.ResJointThm.rhoJ_kmixAct (carrierKH t) (carrierKH_sum_one sem meets t) σ
        (fun v hv q => APFSib.MeetWorldThm.shares_of_gform4 _ (gf_carrierKH sem meets hG t q) v hv)
  · exact fun ρ hρ ε hε =>
      APFSib.JointStates.every_density_of_rank_four_is_approached_by_the_matrix_of_a_mixture_of_joints ρ hρ ε hε
  · intro Q hQ ε hε
    exact rhoJ_near_unitaryH sem meets hG Inv hmeet hleft hright Q hQ ε hε s0 h0

end APFSib.JointFragHThm
