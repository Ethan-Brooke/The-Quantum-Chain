/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_every_process_tree_of_the_world_of_two_carriers_and_two_helpers_acts_on_the_two_carriers_joint_through_its_carriers_maps_item_vi_on_rank_four
title: Every process tree of the world of two carriers and two helpers acts on the two carriers' joint through its
 carriers' maps: item (vi) on rank four
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 11:02 Pacific: "proceed", to this seat's list of 10:52 (item 4). Row 181's theorem for
 the world of two pairs with meetings, whose route this follows; row 185's world of two carriers and two helpers.
status: THEOREMS, under any rule of meeting, given hG: that every branch map of the one world is a rational-sized
 scalar times a Gaussian matrix, as row 181 asks.
statement:
 1. rhoJ_kmixAct: a family of carriers' maps summing to one, each leaving of every joint of weight other than nought
    a rational share of its weight as a multiple of a joint, acts on a mixture's matrix through the maps.
 2. gf_onWay4, gf_meetK4, gf_jsem4, gf_leafKM, gf_helpersIn, gf_readOut, gf_carrierKF: given hG, every carriers' map
    of every tree is a rational-sized scalar times a Gaussian matrix.
 3. carrierKF_sum_one, carrierKF_sum_one_corners: the carriers' maps in row sum to one.
 4. the_world_of_two_carriers_and_two_helpers_acts_on_the_joint_through_the_carriers_maps: ProcessRep, item (vi), for
    the pair fragment's representation of rank four and the processes resProcs.
note: hG for the one world's own instruments is the builder's (owed since row 181); it is not typed here. No lane.
 No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheJointOfTheTwoCarriersInTheWorldOfTwoCarriersAndTwoHelpersItsCarriersMapsInRowAFamilyOfMapsActingOnMixturesOfJointsAndItsProcesses
import Theorems.Thm_APFSib_the_world_of_two_pairs_with_meetings_has_complete_instruments_its_process_trees_give_the_carriers_maps_summing_to_one_and_act_on_the_joint_through_them
import Theorems.Thm_APFSib_with_its_slots_exact_the_CZ_resource_tree_acts_on_the_two_carriers_as_CZ_with_a_weight_p_and_otherwise_leaves_them_as_they_were

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.CZResource APFSib.ResWorld APFSib.ResWorldThm APFSib.MeetWorld
  APFSib.MeetWorldThm APFSib.JointBridge APFSib.ResJoint

namespace APFSib.ResJointThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

section Act

/-- A family of carriers' maps summing to one, each leaving of every joint of weight other than nought a rational
share of its weight as a multiple of a joint, acts on a mixture's matrix through the maps, read on the corners in
row. -/
theorem rhoJ_kmixAct {m : ℕ} (K : Fin m → M4) (hsum : ∑ q, (K q)ᴴ * K q = 1) (σ : JMix)
    (hX : ∀ v : APFPaper6.TwoWays.Joint2, jweight v ≠ 0 → ∀ q,
      (∃ r : ℚ, 0 ≤ r ∧ (r : ℝ) * (jweight v : ℝ) =
        ∑ c, Complex.normSq ((K q *ᵥ APFSib.Place.toC v) c)) ∧
      (∃ u : APFPaper6.TwoWays.Joint2, jweight u ≠ 0 ∧ ∃ c : ℂ,
        K q *ᵥ APFSib.Place.toC v = c • APFSib.Place.toC u)) :
    rhoJ (kmixAct K σ) = ∑ q, (K q).submatrix corners.symm corners.symm * rhoJ σ *
      ((K q).submatrix corners.symm corners.symm)ᴴ := by
  obtain ⟨n, c, hpos, hsum'⟩ := σ
  have hshare : ∀ i, ∑ q, leafShareJ (K q *ᵥ APFSib.Place.toC (c i).2) (c i).2 = 1 := by
    intro i
    have hv := (hpos i).2
    have h1 : ((∑ q, leafShareJ (K q *ᵥ APFSib.Place.toC (c i).2) (c i).2 : ℚ) : ℝ) *
        (jweight (c i).2 : ℝ) = (jweight (c i).2 : ℝ) := by
      push_cast
      rw [Finset.sum_mul]
      simp only [fun q => (leafShareJ_spec _ _ (hX _ hv q).1).2]
      rw [nsq_carriers _ hsum, nsq_toC]
    have h2 : ((∑ q, leafShareJ (K q *ᵥ APFSib.Place.toC (c i).2) (c i).2 : ℚ) : ℝ) = 1 := by
      have := jweight_pos _ hv
      field_simp at h1
      nlinarith [h1]
    exact_mod_cast h2
  have hT : ∑ k, kmixQ K ⟨n, c, hpos, hsum'⟩ k = 1 := by
    unfold kmixQ
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun p : Fin n × Fin m =>
        (c p.1).1 * leafShareJ (K p.2 *ᵥ APFSib.Place.toC (c p.1).2) (c p.1).2)
      (fun k => rfl)]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hshare, mul_one]
    exact hsum'
  unfold kmixAct
  rw [dif_pos (by rw [hT]; norm_num)]
  rw [rhoJ_eq, rhoJ_eq]
  simp only [hT, div_one]
  refine (Fintype.sum_equiv finProdFinEquiv.symm _
    (fun p : Fin n × Fin m =>
      (((((c p.1).1 * leafShareJ (K p.2 *ᵥ APFSib.Place.toC (c p.1).2) (c p.1).2 : ℚ) : ℝ) /
        (jweight (leafNumJ (K p.2 *ᵥ APFSib.Place.toC (c p.1).2)) : ℝ) : ℝ) : ℂ) •
        ketN (jvec (leafNumJ (K p.2 *ᵥ APFSib.Place.toC (c p.1).2))))
    (fun k => rfl)).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [ad_sum_smulN]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [ad_ketN, submatrix_mulVec_jvec]
  have hv := (hpos i).2
  obtain ⟨hu, cc, hcc⟩ := leafNumJ_spec _ (hX _ hv q).2
  refine component4 _ _ _ _ _ cc hv hu ?_ ?_
  · rw [nsq_corners]
    exact (leafShareJ_spec _ _ (hX _ hv q).1).2
  · funext k
    have hk := congrFun hcc (corners.symm k)
    show (K q *ᵥ APFSib.Place.toC (c i).2) (corners.symm k) = _
    rw [hk]
    rfl

end Act

section Gauss

/-- A map on one of the four numbers that is a rational-sized scalar times a Gaussian matrix is such on the four. -/
theorem gf_onWay4 (i : Fin 4) (K : M2')
    (h : ∃ (lam : ℂ) (r : ℚ) (G : M2'), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ K = lam • G) :
    ∃ (lam : ℂ) (r : ℚ) (G : Matrix W4 W4 ℂ), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ onWay4 i K = lam • G := by
  obtain ⟨lam, r, G, hr, hG, rfl⟩ := h
  refine ⟨lam, r, onWay4 i G, hr, fun x y => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hG (side4 i x) (side4 i y)
    by_cases hc : ∀ k : Fin 4, k ≠ i → side4 k x = side4 k y
    · exact ⟨z, by simp only [onWay4, Matrix.of_apply, if_pos hc, mul_one, hz]⟩
    · exact ⟨0, by simp only [onWay4, Matrix.of_apply, if_neg hc, mul_zero, map_zero]⟩
  · ext x y
    simp only [onWay4, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem gf_meetK4 (i j : Fin 4) (b : Bool) :
    ∃ (lam : ℂ) (r : ℚ) (G : Matrix W4 W4 ℂ), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ meetK4 i j b = lam • G := by
  refine ⟨1, 1, meetK4 i j b, by simp, fun x y => ?_, by simp⟩
  by_cases hxy : x = y
  · subst hxy
    by_cases h : decide (side4 i x = side4 j x) = b
    · exact ⟨1, by simp only [meetK4, Matrix.diagonal_apply_eq, if_pos h, map_one]⟩
    · exact ⟨0, by simp only [meetK4, Matrix.diagonal_apply_eq, if_neg h, map_zero]⟩
  · exact ⟨0, by simp only [meetK4, Matrix.diagonal_apply_ne _ hxy, map_zero]⟩

variable {S : Type} {A : S → Type}

/-- Where every branch map of the one world is a rational-sized scalar times a Gaussian matrix, so is every map of
every instrument of the world of two carriers and two helpers. -/
theorem gf_jsem4 (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (hG : ∀ s (a : A s) j, ∃ (lam : ℂ) (r : ℚ) (G : M2'), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (sem s a).K j = lam • G)
    (s : Fin 4 → S) (a : JAct4 A meets s) (j : Fin (jsem4 sem meets s a).n) :
    ∃ (lam : ℂ) (r : ℚ) (G : Matrix W4 W4 ℂ), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (jsem4 sem meets s a).K j = lam • G := by
  rcases a with ⟨i, a⟩ | ⟨⟨⟨i, i'⟩, hii⟩⟩
  · exact gf_onWay4 i _ (hG (s i) a j)
  · exact gf_meetK4 i i' _

theorem gf_leafKM {J : Type} {B : J → Type} {isem : ∀ s, B s → InstM W4 J}
    (hG : ∀ s (b : B s) j, ∃ (lam : ℂ) (r : ℚ) (G : Matrix W4 W4 ℂ), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (isem s b).K j = lam • G)
    {s : J} (t : TreeM B isem s) (l : Fin (leafNM t)) :
    ∃ (lam : ℂ) (r : ℚ) (G : Matrix W4 W4 ℂ), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ leafKM t l = lam • G := by
  induction t with
  | done s => exact gf_one
  | step s b child ih =>
    obtain ⟨j, l', hl⟩ := leaf_stepM s b child l
    rw [hl]
    exact gf_mul _ _ (ih j l') (hG s b j)

theorem gf_helpersIn :
    ∃ (lam : ℂ) (r : ℚ) (G : Matrix W4 (Fin 2 × Fin 2) ℂ), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ helpersIn = lam • G := by
  refine ⟨1 / 2, 1 / 4, resIn fun _ => 1, ?_, fun x y => ?_, ?_⟩
  · rw [Complex.normSq_div, Complex.normSq_one, Complex.normSq_ofNat]
    norm_num
  · by_cases h : x.1 = y
    · exact ⟨1, by simp only [resIn, Matrix.of_apply, if_pos h, map_one]⟩
    · exact ⟨0, by simp only [resIn, Matrix.of_apply, if_neg h, map_zero]⟩
  · rw [helpersIn, ← resIn_smul]
    congr 1
    funext ab
    simp

theorem gf_readOut (h : Fin 2 × Fin 2) :
    ∃ (lam : ℂ) (r : ℚ) (G : Matrix (Fin 2 × Fin 2) W4 ℂ), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ readOut h = lam • G := by
  refine ⟨1, 1, readOut h, by simp, fun y w => ?_, by simp⟩
  by_cases hc : w.1 = y ∧ w.2 = h
  · exact ⟨1, by simp only [readOut, Matrix.of_apply, if_pos hc, map_one]⟩
  · exact ⟨0, by simp only [readOut, Matrix.of_apply, if_neg hc, map_zero]⟩

theorem gf_carrierKF (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (hG : ∀ s (a : A s) j, ∃ (lam : ℂ) (r : ℚ) (G : M2'), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (sem s a).K j = lam • G)
    {s : Fin 4 → S} (t : TreeM (JAct4 A meets) (jsem4 sem meets) s) (q : Fin (leafNM t * 4)) :
    ∃ (lam : ℂ) (r : ℚ) (G : M4), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ carrierKF t q = lam • G :=
  gf_mul _ _ (gf_mul _ _ (gf_readOut _) (gf_leafKM (gf_jsem4 sem meets hG) t _)) gf_helpersIn

end Gauss

section Rep

variable {S : Type} {A : S → Type}

theorem carrierKF_sum_one (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) {s : Fin 4 → S}
    (t : TreeM (JAct4 A meets) (jsem4 sem meets) s) :
    ∑ q, (carrierKF t q)ᴴ * carrierKF t q = 1 := by
  have h := carriers_sum_one sem meets t
  rw [← h]
  refine Fintype.sum_equiv (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) corners.symm)) _ _
    (fun q => rfl)

theorem carrierKF_sum_one_corners (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) {s : Fin 4 → S}
    (t : TreeM (JAct4 A meets) (jsem4 sem meets) s) :
    ∑ q, ((carrierKF t q).submatrix corners.symm corners.symm)ᴴ *
      (carrierKF t q).submatrix corners.symm corners.symm = 1 := by
  have h := carrierKF_sum_one sem meets t
  ext k l
  have hkl := congrFun (congrFun h (corners.symm k)) (corners.symm l)
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply] at hkl ⊢
  rw [APFSib.TwoPairs.one_corners k l, ← hkl]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  exact Equiv.sum_comp corners.symm
    (fun x => star (carrierKF t q x (corners.symm k)) * carrierKF t q x (corners.symm l))

/-- **Item (vi) on the joint of the world of two carriers and two helpers.** Where every branch map of the one
world is a rational-sized scalar times a Gaussian matrix, every process tree of the world, under any rule of meeting,
acts on the two carriers' joint, in its representation of rank four, through the carriers' maps: the helpers at both
sides, the tree run, the helpers' last corners forgotten. -/
theorem the_world_of_two_carriers_and_two_helpers_acts_on_the_joint_through_the_carriers_maps
    (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (hG : ∀ s (a : A s) j, ∃ (lam : ℂ) (r : ℚ) (G : M2'), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (sem s a).K j = lam • G)
    (s0 : Fin 4 → S) :
    APFTarget.ProcessRep
      ({ n := 4
         ρ := rhoJ
         e := fun x => Matrix.of fun k l =>
           APFTarget.kron (APFSib.Fragment.eff x.1) (APFSib.Fragment.eff x.2) (corners.symm k) (corners.symm l)
         effects_pos := fun x => APFSib.TwoPairs.pairEff_pos x.1 x.2
         states_density := jstates_density
         meas_sum := fun m => APFSib.TwoPairs.pair_meas_sum m.1.2 m.2.2
         weight_trace := fun σ x => APFSib.TwoPairs.pair_weight_trace σ x } :
        APFTarget.SoundRep (APFSib.TwoPairs.pairFragment A sem (s0 0) A sem (s0 1)))
      (resProcs sem meets s0) := by
  intro t
  refine ⟨leafNM t * 4, fun q => (carrierKF t q).submatrix corners.symm corners.symm, ?_, fun σ => ?_⟩
  · simp only [ct_eq4]
    exact carrierKF_sum_one_corners sem meets t
  · simp only [ct_eq4]
    exact rhoJ_kmixAct (carrierKF t) (carrierKF_sum_one sem meets t) σ
      (fun v hv q => shares_of_gform4 _ (gf_carrierKF sem meets hG t q) v hv)

end Rep

end APFSib.ResJointThm
