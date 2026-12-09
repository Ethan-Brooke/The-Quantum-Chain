/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_every_gate_tree_of_the_read_world_is_one_of_the_held_world_so_for_the_one_world_given_the_prep_the_held_worlds_joint_fragment_meets_KProcessUnitary
title: Every gate tree of the world whose meetings are read is one of the world whose meetings are held or read; so
 for the one world, given the prep, the held world's joint fragment meets KProcessUnitary
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 16:53 Pacific: "proceed as advised" (RULING of 16:54); 17:30: "OK, good proceed. Let's
 get after it goes as far as you can."; 18:12: "Try harder". The builder's MSG_316 (18:03): "yes, please type both
 once in new files of yours ... citing mine." This seat's held world and its joint fragment (APFSib.HoldWorldThm,
 APFSib.JointFragHThm), its row 204 (APFSib.PhaseTryCarThm) and row 198's corrections (APFSib.PhaseTryThm). The
 builder's chaining (APFOne.ChainThm: chain_universal, near_rho, sw_half, ct_eq), his row 194 (APFOne.JointUnitaryThm:
 density_entry_le, conj_corners), his one-carrier gates (APFOne.LiftThm: gates_on_one_carrier,
 restricted_keeps_parity, the_gadget_and_quarter_word_alone_come_near_every_unitary), his world_hG and his unit axis
 for the x-reading, all cited and left as filed.
status: THEOREMS. The last is conditional on the prep, as row 204 is.
statement:
 1. leafK_at, leafEnd_at, sum_step, all_step: a step's leaves are, branch by branch, its children's.
 2. heldOf_sum, heldOf_all, heldOf_ends, heldOf_product, heldOf_chanW, heldOf_near: a tree of the read world and the
    same tree in the held world have the same leaves, ends, carriers' channel and nearness.
 3. a_gate_tree_of_the_read_world_is_one_of_the_held_world.
 4. every_unitary_on_rank_four_is_approached_on_the_carriers_of_the_held_world, rhoJ_near_unitary_of_the_held_world:
    the builder's row 194, followed for the held world with gate trees given.
 5. given_the_read_worlds_gate_trees_the_held_worlds_joint_fragment_meets_process_saturation.
 6. for_the_one_world_given_the_prep_the_held_worlds_joint_fragment_meets_KProcessUnitary: for the one world's four
    instruments and every rule of meeting, given a prep as row 204 asks, at every s0 whose carriers share a parity
    the held world's joint fragment has a sound representation of rank four with item (vi), the state clause and
    KProcessUnitary.
note: The prep is not built here. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ATreeOfTheReadWorldAsATreeOfTheHeldWorldWhereAProgramSetsItsContinuationRunsOfTheQuarterWordAsProgramsAndThePrepFromTwoWalksTheMakingAndTwoRuns
import Theorems.Thm_APFSib_the_joint_fragment_of_the_world_whose_meetings_are_held_has_a_sound_representation_of_rank_four_and_where_the_carriers_meet_meets_KProcessUnitary_with_no_CZ_tree
import Theorems.Thm_APFSib_tries_whose_prep_has_a_chance_set_by_the_carriers_situations_are_the_chainings_CZ_gate_and_for_the_one_world_given_such_a_prep_KProcessUnitary_on_the_joint

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm APFSib.JointBridge APFSib.TwoPairs
  APFSib.CZResource APFSib.ResRetry APFOne.Chain APFOne.ChainThm APFSib.HoldWorld APFSib.HoldWorldThm
  APFSib.JointFragH APFSib.JointFragHThm APFSib.PrepProg

namespace APFSib.HeldOfThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

section Leaves

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {B : J → Type} {isem : ∀ s, B s → InstM ι J}

theorem leafK_at (s : J) (b : B s) (child : (j : Fin (isem s b).n) → TreeM B isem ((isem s b).next j))
    (j : Fin (isem s b).n) (l' : Fin (leafNM (child j))) :
    leafKM (TreeM.step s b child) (finSigmaFinEquiv ⟨j, l'⟩) = leafKM (child j) l' * (isem s b).K j := by
  have key : ∀ σ : (Σ j, Fin (leafNM (child j))), σ = ⟨j, l'⟩ →
      leafKM (child σ.1) σ.2 * (isem s b).K σ.1 = leafKM (child j) l' * (isem s b).K j := by
    rintro σ rfl
    rfl
  exact key _ (Equiv.symm_apply_apply _ _)

omit [Fintype ι] [DecidableEq ι] in
theorem leafEnd_at (s : J) (b : B s) (child : (j : Fin (isem s b).n) → TreeM B isem ((isem s b).next j))
    (j : Fin (isem s b).n) (l' : Fin (leafNM (child j))) :
    leafEndM (TreeM.step s b child) (finSigmaFinEquiv ⟨j, l'⟩) = leafEndM (child j) l' := by
  have key : ∀ σ : (Σ j, Fin (leafNM (child j))), σ = ⟨j, l'⟩ → leafEndM (child σ.1) σ.2 = leafEndM (child j) l' := by
    rintro σ rfl
    rfl
  exact key _ (Equiv.symm_apply_apply _ _)

/-- A sum over the leaves of a step is the sum, branch by branch, over the leaves of its children. -/
theorem sum_step {β : Type} [AddCommMonoid β] (s : J) (b : B s)
    (child : (j : Fin (isem s b).n) → TreeM B isem ((isem s b).next j)) (F : Matrix ι ι ℂ → J → β) :
    ∑ l, F (leafKM (TreeM.step s b child) l) (leafEndM (TreeM.step s b child) l) =
      ∑ j, ∑ l' : Fin (leafNM (child j)), F (leafKM (child j) l' * (isem s b).K j) (leafEndM (child j) l') :=
  (Fintype.sum_equiv (finSigmaFinEquiv (n := fun j => leafNM (child j))).symm _
    (fun x : (Σ j, Fin (leafNM (child j))) => F (leafKM (child x.1) x.2 * (isem s b).K x.1) (leafEndM (child x.1) x.2))
    (fun _ => rfl)).trans (Fintype.sum_sigma _)

/-- What holds of every leaf of a step is what holds, branch by branch, of every leaf of its children. -/
theorem all_step (s : J) (b : B s) (child : (j : Fin (isem s b).n) → TreeM B isem ((isem s b).next j))
    (P : Matrix ι ι ℂ → J → Prop) :
    (∀ l, P (leafKM (TreeM.step s b child) l) (leafEndM (TreeM.step s b child) l)) ↔
      ∀ j (l' : Fin (leafNM (child j))), P (leafKM (child j) l' * (isem s b).K j) (leafEndM (child j) l') := by
  constructor
  · intro h j l'
    have := h (finSigmaFinEquiv ⟨j, l'⟩)
    rwa [leafK_at, leafEnd_at] at this
  · intro h l
    exact h _ _

end Leaves

section Embedding

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool}

/-- A tree of the read world and the same tree in the held world have the same sums over their leaves. -/
theorem heldOf_sum {β : Type} [AddCommMonoid β] {s : Fin 4 → S} (t : TreeM (JAct4 A meets) (jsem4 sem meets) s) :
    ∀ F : Matrix W4 W4 ℂ → (Fin 4 → S) → β,
      ∑ l, F (leafKM (heldOf t) l) (leafEndM (heldOf t) l) = ∑ l, F (leafKM t l) (leafEndM t l) := by
  induction t with
  | done s => exact fun F => rfl
  | step s b child ih =>
    intro F
    exact (sum_step (isem := jsem4H sem meets) s (Sum.inl b) (fun j => heldOf (child j)) F).trans
      ((Finset.sum_congr rfl (fun j _ => ih j (fun M e => F (M * (jsem4 sem meets s b).K j) e))).trans
        (sum_step (isem := jsem4 sem meets) s b child F).symm)

/-- What holds of every leaf of a tree of the read world holds of every leaf of the same tree in the held world. -/
theorem heldOf_all {s : Fin 4 → S} (t : TreeM (JAct4 A meets) (jsem4 sem meets) s) :
    ∀ P : Matrix W4 W4 ℂ → (Fin 4 → S) → Prop, (∀ l, P (leafKM t l) (leafEndM t l)) →
      ∀ l, P (leafKM (heldOf t) l) (leafEndM (heldOf t) l) := by
  induction t with
  | done s => exact fun P h l => h l
  | step s b child ih =>
    intro P h
    have h' := (all_step (isem := jsem4 sem meets) s b child P).mp h
    exact (all_step (isem := jsem4H sem meets) s (Sum.inl b) (fun j => heldOf (child j)) P).mpr
      (fun j l' => ih j (fun M e => P (M * (jsem4 sem meets s b).K j) e) (h' j) l')

theorem heldOf_ends (Inv : (Fin 4 → S) → Prop) {s : Fin 4 → S} (t : TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (h : EndsIn Inv t) : EndsIn Inv (heldOf t) :=
  heldOf_all t (fun _ e => Inv e) h

theorem heldOf_product {s : Fin 4 → S} (t : TreeM (JAct4 A meets) (jsem4 sem meets) s) (h : ProductLeaves t) :
    ProductLeaves (heldOf t) :=
  heldOf_all t (fun M _ => ∃ A' Bm : M4, M = APFTarget.kron A' Bm) h

theorem heldOf_chanW {s : Fin 4 → S} (t : TreeM (JAct4 A meets) (jsem4 sem meets) s) (w : Fin 2 × Fin 2 → ℂ)
    (ρ : M4) : chanW (heldOf t) w ρ = chanW t w ρ := by
  unfold chanW
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact heldOf_sum t (fun M _ => ∑ h : Fin 2 × Fin 2, (readOut h * M * resIn w) * ρ * (readOut h * M * resIn w)ᴴ)

theorem heldOf_near (δ : ℝ) {s : Fin 4 → S} (t : TreeM (JAct4 A meets) (jsem4 sem meets) s) (g : M4)
    (h : NearR δ t g) : NearR δ (heldOf t) g := by
  intro w v i j
  rw [heldOf_chanW]
  exact h w v i j

/-- **Every gate tree of the read world is a gate tree of the held world.** A tree of the world whose meetings are
read, with product leaves, ending where a condition holds and near a turn, is as a tree of the world whose meetings
are held or read the same. -/
theorem a_gate_tree_of_the_read_world_is_one_of_the_held_world (Inv : (Fin 4 → S) → Prop) (δ : ℝ) (g : M4)
    {s : Fin 4 → S} (h : ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s,
      ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t g) :
    ∃ t : TreeM (JAct4H A meets) (jsem4H sem meets) s, ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t g := by
  obtain ⟨t, hp, he, hn⟩ := h
  exact ⟨heldOf t, heldOf_product t hp, heldOf_ends Inv t he, heldOf_near δ t g hn⟩

end Embedding

section Saturation

variable {S : Type} {A : S → Type}

theorem every_unitary_on_rank_four_is_approached_on_the_carriers_of_the_held_world
    (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (Inv : (Fin 4 → S) → Prop)
    (hleft : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4H A meets) (jsem4H sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron V 1))
    (hright : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4H A meets) (jsem4H sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron 1 V))
    (hcz : ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4H A meets) (jsem4H sem meets) s, ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t czM)
    (Q : M4) (hQ : APFTarget.ct Q * Q = 1) (ε : ℝ) (hε : 0 < ε) (s0 : Fin 4 → S) (h0 : Inv s0) :
    ∃ t : TreeM (JAct4H A meets) (jsem4H sem meets) s0,
      ∀ (ρ : M4) (i i' : Fin 2 × Fin 2),
        ‖(∑ q, carrierK4H t q * ρ * (carrierK4H t q)ᴴ - Q * ρ * APFTarget.ct Q : M4) i i'‖ ≤
          ε * ∑ a, ∑ b, ‖ρ a b‖ := by
  rw [ct_eq] at hQ ⊢
  obtain ⟨t, _, _, hn⟩ := chain_universal (fun s a => jsem4H_complete sem meets s a) Inv hleft hright hcz Q hQ
    (ε / 8) (by positivity) s0 h0
  have hδ : (0 : ℝ) ≤ ε / 8 := by positivity
  refine ⟨t, fun ρ i i' => ?_⟩
  have h := near_rho t Q (ε / 8) hδ hn (fun _ => 1 / 2) ρ i i'
  rw [sw_half, Complex.ofReal_one, one_smul, ← carriersH_channel] at h
  have hs : 0 ≤ ∑ a, ∑ b, ‖ρ a b‖ := Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => norm_nonneg _))
  nlinarith

theorem rhoJ_near_unitary_of_the_held_world (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (hG : ∀ s (a : A s) j, ∃ (lam : ℂ) (r : ℚ) (G : Matrix (Fin 2) (Fin 2) ℂ), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (sem s a).K j = lam • G)
    (Inv : (Fin 4 → S) → Prop)
    (hleft : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4H A meets) (jsem4H sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron V 1))
    (hright : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4H A meets) (jsem4H sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron 1 V))
    (hcz : ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4H A meets) (jsem4H sem meets) s, ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t czM)
    (Q' : Matrix (Fin 4) (Fin 4) ℂ) (hQ' : APFTarget.ct Q' * Q' = 1) (ε : ℝ) (hε : 0 < ε) (s0 : Fin 4 → S)
    (h0 : Inv s0) :
    ∃ t : TreeM (JAct4H A meets) (jsem4H sem meets) s0, ∀ σ : JMix,
      APFTarget.Near ε (rhoJ (APFSib.ResJoint.kmixAct (carrierKH t) σ)) (Q' * rhoJ σ * APFTarget.ct Q') := by
  have hct : ∀ {a b : Type} (M : Matrix a b ℂ), APFTarget.ct M = Mᴴ := fun M => by ext i j; rfl
  have hQ : APFTarget.ct (Q'.submatrix corners corners) * Q'.submatrix corners corners = 1 := by
    rw [hct, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ← hct, hQ', Matrix.submatrix_one_equiv]
  obtain ⟨t, ht⟩ := every_unitary_on_rank_four_is_approached_on_the_carriers_of_the_held_world sem meets Inv
    hleft hright hcz (Q'.submatrix corners corners) hQ (ε / 32) (by positivity) s0 h0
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

/-- **Given the gate trees of the world whose meetings are read, the joint fragment of the world whose meetings are
held or read meets KProcessUnitary.** Where every branch map is a rational-sized scalar times a Gaussian matrix, and
trees of the read world with product leaves, ending where `Inv` holds, come near each one-carrier unitary and near
CZ: at every `s0` where `Inv` holds, the held world's joint fragment has a sound representation of rank four with
item (vi), the state clause and KProcessUnitary. -/
theorem given_the_read_worlds_gate_trees_the_held_worlds_joint_fragment_meets_process_saturation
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
    exact rhoJ_near_unitary_of_the_held_world sem meets hG Inv
      (fun V hV δ hδ s hs => a_gate_tree_of_the_read_world_is_one_of_the_held_world Inv δ _ (hleft V hV δ hδ s hs))
      (fun V hV δ hδ s hs => a_gate_tree_of_the_read_world_is_one_of_the_held_world Inv δ _ (hright V hV δ hδ s hs))
      (fun δ hδ s hs => a_gate_tree_of_the_read_world_is_one_of_the_held_world Inv δ _ (hcz δ hδ s hs))
      Q hQ ε hε s0 h0

end Saturation

section TheOneWorld

open APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw APFSib.PhaseTryCarThm

/-- **For the one world, given the prep, the held world's joint fragment meets KProcessUnitary.** For the one world's
four instruments and every rule of meeting: given a prep as row 204 asks (its decomposition, its resets to flat
resources with unit phases, a chance set by the carriers' situations where they share a parity, and the carriers
staying), at every `s0` whose carriers share a parity the joint fragment of the world whose meetings are held or read
has a sound representation of rank four with item (vi), the state clause and KProcessUnitary. The ruling of 16:53
costs the theorem of row 204 nothing. -/
theorem for_the_one_world_given_the_prep_the_held_worlds_joint_fragment_meets_KProcessUnitary
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (meets : Sit → Sit → Bool)
    (prepC : (Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ∀ s, TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s) →
      ∀ s, TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s)
    (nP : (Fin 4 → Sit) → ℕ) (tagP : ∀ s, Fin (nP s) → Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)))
    (endP : ∀ s, Fin (nP s) → (Fin 4 → Sit)) (KP : ∀ s, Fin (nP s) → M4)
    (hsum : ∀ (k : Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ∀ s, TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s)
      (s : Fin 4 → Sit) (Φ : Matrix W4 W4 ℂ → M4),
      ∑ l, Φ (leafKM (prepC k s) l) =
        ∑ p, ∑ l' : Fin (leafNM (k (tagP s p) (endP s p))),
          Φ (leafKM (k (tagP s p) (endP s p)) l' * APFTarget.kron (1 : M4) (KP s p)))
    (hleaf : ∀ (k : Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ∀ s, TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s)
      (s : Fin 4 → Sit) (l : Fin (leafNM (prepC k s))),
      ∃ (p : Fin (nP s)) (l' : Fin (leafNM (k (tagP s p) (endP s p)))),
        leafKM (prepC k s) l = leafKM (k (tagP s p) (endP s p)) l' * APFTarget.kron (1 : M4) (KP s p) ∧
        leafEndM (prepC k s) l = leafEndM (k (tagP s p) (endP s p)) l')
    (hsucc : ∀ s p h, tagP s p = some h → (∀ x, ‖h.1 x‖ = 1) ∧ (∀ y, ‖h.2 y‖ = 1) ∧
      ∀ v : Fin 2 × Fin 2 → ℂ, ∃ c : ℂ, KP s p *ᵥ v = c • flatRes h.1 h.2)
    (q : Sit → Sit → ℝ) (hq0 : ∀ c t, 0 < q c t) (hq1 : ∀ c t, q c t ≤ 1)
    (hq : ∀ s, APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2 → ∀ (v : Fin 2 × Fin 2 → ℂ),
      ∑ p, (if (tagP s p).isSome = true ∧
        meets (endP s p 0) (endP s p 2) = true ∧ meets (endP s p 1) (endP s p 3) = true then 0
      else startWeight (KP s p *ᵥ v)) ≤ (1 - q (s 0) (s 1)) * startWeight v)
    (hkeep : ∀ s p, endP s p 0 = s 0 ∧ endP s p 1 = s 1)
    (s0 : Fin 4 → Sit) (hs0 : APFOne.Parity.par (s0 0).2.2 = APFOne.Parity.par (s0 1).2.2) :
    ∃ R : APFTarget.SoundRep (jointFragmentH sem meets s0), R.n = 4 ∧
      APFTarget.ProcessRep R (jointProcsH sem meets s0) ∧
      (∀ ρ : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.Density ρ → ∀ ε : ℝ, 0 < ε →
        ∃ s, APFTarget.Near ε (R.ρ s) ρ) ∧
      APFTarget.KProcessUnitary R (jointProcsH sem meets s0) := by
  have hG := APFOne.FrameThm.world_hG sem h0 h1 h2 h3
  obtain ⟨hl, hr⟩ := APFOne.LiftThm.gates_on_one_carrier sem meets (fun _ b => bif b then (2 : Fin 4) else 0)
    (fun s : Fin 4 → Sit => APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2)
    (fun s b j hs => by
      show APFOne.Parity.par ((Function.update s 0 _) 0).2.2 = APFOne.Parity.par ((Function.update s 0 _) 1).2.2
      rw [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
        APFOne.LiftThm.restricted_keeps_parity sem h0 h2 (s 0) b j]
      exact hs)
    (fun s b j hs => by
      show APFOne.Parity.par ((Function.update s 1 _) 0).2.2 = APFOne.Parity.par ((Function.update s 1 _) 1).2.2
      rw [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
        APFOne.LiftThm.restricted_keeps_parity sem h0 h2 (s 1) b j]
      exact hs)
    (fun x V hV ε hε => APFOne.LiftThm.the_gadget_and_quarter_word_alone_come_near_every_unitary sem h0 h2 x V hV ε hε)
  obtain ⟨rdSide, axis, hc, hax⟩ := APFOne.ReadAxisThm.the_x_reading_leaves_a_corner_read_on_a_unit_axis sem h1
  have hrd : ∀ (x : Sit) (j : Fin (sem x ((fun _ => (1 : Fin 4)) x)).n), ∃ (κ : ℂ) (y : Fin 2 → ℂ),
      (sem x ((fun _ => (1 : Fin 4)) x)).K j = κ • Matrix.vecMulVec y (rowAxis (rdSide x j) (axis x)) :=
    fun x j => by
      obtain ⟨κ, h⟩ := hc x j
      exact ⟨κ, _, h⟩
  have hcz := the_retries_whose_prep_has_a_chance_set_by_the_carriers_are_the_chainings_CZ_gate sem meets prepC
    (fun _ => 1) rdSide axis hrd hax
    (fun s : Fin 4 → Sit => APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2)
    (fun s s' e0 e1 hs => by show APFOne.Parity.par (s' 0).2.2 = APFOne.Parity.par (s' 1).2.2; rw [← e0, ← e1]; exact hs)
    nP tagP endP KP hsum hleaf hsucc q hq0 hq1 hq hkeep
    (fun s hs p => by
      show APFOne.Parity.par (endP s p 0).2.2 = APFOne.Parity.par (endP s p 1).2.2
      rw [(hkeep s p).1, (hkeep s p).2]
      exact hs)
    (fun δ' hδ' => APFSib.PhaseTryThm.for_the_one_world_phase_corrections_near_their_mark sem h0 h2 meets δ' hδ')
  exact given_the_read_worlds_gate_trees_the_held_worlds_joint_fragment_meets_process_saturation sem meets hG
    (fun s : Fin 4 → Sit => APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2) hl hr hcz s0 hs0

end TheOneWorld

end APFSib.HeldOfThm
