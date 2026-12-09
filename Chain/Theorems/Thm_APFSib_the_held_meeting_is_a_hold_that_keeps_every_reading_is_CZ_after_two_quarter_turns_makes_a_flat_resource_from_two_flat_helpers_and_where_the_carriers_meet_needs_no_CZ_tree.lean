/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_the_held_meeting_is_a_hold_that_keeps_every_reading_is_CZ_after_two_quarter_turns_makes_a_flat_resource_from_two_flat_helpers_and_where_the_carriers_meet_needs_no_CZ_tree
title: The held meeting is a hold that keeps every reading; it is CZ after two quarter turns; it makes a flat resource
 from two flat helpers; and where the carriers meet, every unitary on the two is approached with no CZ tree asked for
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 16:53 Pacific: "proceed as advised" (RULING of 16:54); 17:30: "OK, good proceed. Let's
 get after it goes as far as you can." This seat's Def of the world whose meetings are held or read
 (APFSib.HoldWorld). This seat's rows 185 and 187 (APFSib.ResWorldThm, APFSib.ResJointThm) and the typed hold of the
 pull-back seat (APFPaper5.K2.IsHold). The builder's chaining (APFOne.ChainThm, pass 311): chanW_of_products,
 chain_closure, chain_universal, kron_left_unitary, kron_right_unitary, sw_nonneg.
status: THEOREMS, on the SUPPLIED world of the Def.
statement:
 1. The turn: qturn2_unitary, qturn2_unitary', qturn2_sq (its square is the half turn of each side's far side),
    qturn2_pow_four, qturn2_three_undo, kron_diag, qturn2_eq_cz (CZ after a quarter turn of the far side on each
    number), cz_of_qturn2, qturn2_comm_diagonal (it keeps every reading on the corners), qturn2_is_hold (a hold under
    IsHold, with the identity permutation and no flip, for every table), qturn2_keeps_weight, qturn2_flat (two flat
    numbers, met by the hold, hold a multiple, not nought, of a flat resource with unit phases), and
    qturn2_known_partner (met with a partner on a known side, a number is turned a quarter turn and the partner left
    as it was).
 2. On the four numbers: meetHold4_unitary, meetHold4_comm_diagonal, meetHold4_keeps_the_mark (the held meeting
    commutes with the mark of the pair read), meetHold4_carriers, meetHold4_helpers, gf_meetHold4.
 3. The world: jsem4H_complete, gf_jsem4H, carriersH_sum_one, carrierKH_sum_one, carrierKH_sum_one_corners,
    gf_carrierKH, and the_world_whose_meetings_are_held_acts_on_the_joint_through_the_carriers_maps (item (vi) on
    rank four, as row 187 for row 185's world).
 4. The held meeting of the carriers: holdCT_leaf, holdCT_end, holdCT_count, holdCT_product, holdCT_channel (from
    every start of the helpers, exactly the parity quarter turn, scaled by the start's weight), holdCT_near,
    sQ_ct_unitary, and every_unitary_on_rank_four_is_approached_where_the_carriers_meet.
 5. What keeps no record: leafNM_pos, one_leaf_trees_are_diagonal (where every instrument of the one world has at
    least two branches, a tree with one leaf is held meetings only, with a diagonal map), carrier_of_diagonal,
    a_tree_that_keeps_no_record_never_mixes_the_carriers_sides, and the_one_worlds_instruments_have_two_branches.
note: Theorem 4's last asks one-carrier trees that end where the carriers meet; for the one world that is not shown
 here. Item 5 says that in this world a side-mixing turn of a carrier with no record is not to be had: the held
 meetings turn phases only. The ticks of the one world, which are not acts of this world, are not looked at. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheMeetingHeldTheParityQuarterTurnOnTwoNumbersCornersAndTheWorldOfTwoCarriersAndTwoHelpersWhoseMeetingsAreHeldOrRead
import Theorems.Thm_APFSib_every_process_tree_of_the_world_of_two_carriers_and_two_helpers_acts_on_the_two_carriers_joint_through_its_carriers_maps_item_vi_on_rank_four
import Definitions.Def_APFOne_TheQuarterWordsRawInstrumentAtEverySituationItsBranchesTheirMapsTheirNextSituationsAndTheMapsAtTheClassPlaces
import Definitions.Def_APFSib_TheOneWorldsCleanGadgetAndXReadingAtEverySituationThePartnersCoinThereFromTheWorldsOwnWordsMovedFromItsClassAndTheScales
import Definitions.Def_APFSib_TheOneWorldsWeakGadgetAtEverySituationThePartnerHeldRawInAnUnbalancedCoinFromTheWorldsOwnWordsWithWeightsOneToTwo
import Theorems.Thm_APFOne_trees_near_each_gate_from_every_start_of_the_helpers_give_for_every_unitary_on_the_two_carriers_a_tree_whose_carriers_channel_is_near_it_on_every_matrix_unit

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.CZResource APFSib.ResWorld APFSib.ResWorldThm APFSib.MeetWorld
  APFSib.MeetWorldThm APFSib.JointBridge APFSib.ResJoint APFSib.ResJointThm APFSib.ResRetry APFSib.HoldWorld

namespace APFSib.HoldWorldThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

section Turn

theorem qturn2_unitary : qturn2ᴴ * qturn2 = 1 := by
  rw [qturn2, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext ab
  by_cases h : ab.1 = ab.2 <;> simp [h, Complex.conj_I]

theorem qturn2_unitary' : qturn2 * qturn2ᴴ = 1 := by
  rw [qturn2, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext ab
  by_cases h : ab.1 = ab.2 <;> simp [h, Complex.conj_I]

theorem qturn2_sq : qturn2 * qturn2 = Matrix.diagonal fun ab => if ab.1 = ab.2 then (1 : ℂ) else -1 := by
  rw [qturn2, Matrix.diagonal_mul_diagonal]
  congr 1
  funext ab
  by_cases h : ab.1 = ab.2 <;> simp [h]

theorem qturn2_pow_four : qturn2 ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq qturn2, qturn2_sq, sq, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext ab
  by_cases h : ab.1 = ab.2 <;> simp [h]

theorem qturn2_three_undo : qturn2 ^ 3 * qturn2 = 1 := by
  rw [← pow_succ, qturn2_pow_four]

theorem kron_diag (a b : Fin 2 → ℂ) :
    APFTarget.kron (Matrix.diagonal a) (Matrix.diagonal b) = Matrix.diagonal fun p : Fin 2 × Fin 2 => a p.1 * b p.2 := by
  ext ⟨x1, x2⟩ ⟨y1, y2⟩
  simp only [APFTarget.kron, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases h1 : x1 = y1 <;> by_cases h2 : x2 = y2 <;> simp [h1, h2]

theorem qturn2_eq_cz : qturn2 = czM * APFTarget.kron sQ sQ := by
  rw [sQ, kron_diag, czM, Matrix.diagonal_mul_diagonal, qturn2]
  congr 1
  funext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp

theorem cz_of_qturn2 : czM = qturn2 * APFTarget.kron sQᴴ 1 * APFTarget.kron 1 sQᴴ := by
  rw [sQ, Matrix.diagonal_conjTranspose, ← Matrix.diagonal_one, kron_diag, kron_diag, qturn2,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, czM]
  congr 1
  funext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [Complex.conj_I]

theorem qturn2_comm_diagonal (f : Fin 2 × Fin 2 → ℂ) : qturn2 * Matrix.diagonal f = Matrix.diagonal f * qturn2 := by
  rw [qturn2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext ab
  ring

theorem qturn2_is_hold (G : Fin 3 → Fin 3 → ℝ) :
    APFPaper5.K2.IsHold readThree id G holdCorner (Equiv.refl (Fin 3)) (fun _ => false) := by
  refine ⟨fun i x => ?_, fun a b => rfl⟩
  show readThree i (holdCorner x) = xor false (readThree i x)
  rw [Bool.false_xor]
  rfl

theorem qturn2_keeps_weight (v : Fin 2 × Fin 2 → ℂ) : startWeight (qturn2 *ᵥ v) = startWeight v := by
  unfold startWeight
  simp only [qturn2, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl (fun ab _ => ?_)
  by_cases h : ab.1 = ab.2 <;> simp [h, Complex.normSq_mul]

theorem qturn2_flat (ua ub : Fin 2 → ℂ) (hua : ‖ua 1‖ = ‖ua 0‖) (hub : ‖ub 1‖ = ‖ub 0‖) (ha : ua 0 ≠ 0)
    (hb : ub 0 ≠ 0) :
    ∃ (c : ℂ) (h1 h2 : Fin 2 → ℂ), c ≠ 0 ∧ (∀ x, ‖h1 x‖ = 1) ∧ (∀ y, ‖h2 y‖ = 1) ∧
      qturn2 *ᵥ (fun ab => ua ab.1 * ub ab.2) = c • flatRes h1 h2 := by
  refine ⟨2 * ua 0 * ub 0, ![1, Complex.I * ua 1 / ua 0], ![1, Complex.I * ub 1 / ub 0],
    mul_ne_zero (mul_ne_zero two_ne_zero ha) hb, fun x => ?_, fun y => ?_, ?_⟩
  · fin_cases x
    · simp
    · simp [Complex.norm_I, hua, div_self (norm_ne_zero_iff.mpr ha)]
  · fin_cases y
    · simp
    · simp [Complex.norm_I, hub, div_self (norm_ne_zero_iff.mpr hb)]
  · funext ⟨a, b⟩
    rw [qturn2, Matrix.mulVec_diagonal]
    fin_cases a <;> fin_cases b
    · simp [flatRes]
      field_simp
    · simp [flatRes]
      field_simp
    · simp [flatRes]
      field_simp
    · simp [flatRes]
      field_simp
      ring_nf
      simp [Complex.I_sq]

/-- **A meeting with a partner on a known side.** The held meeting of a number with a partner on side `k` turns the
number's far side a quarter turn (with `k` the near side) or its near side (with `k` the far side), and leaves the
partner on side `k`: a one-number quarter turn, with no record. -/
theorem qturn2_known_partner (u : Fin 2 → ℂ) (k : Fin 2) :
    qturn2 *ᵥ (fun ab => u ab.1 * if ab.2 = k then 1 else 0) =
      fun ab => ((Matrix.diagonal fun a => if a = k then (1 : ℂ) else Complex.I) *ᵥ u) ab.1 *
        if ab.2 = k then 1 else 0 := by
  funext ⟨a, b⟩
  rw [qturn2, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
  by_cases hb : b = k
  · subst hb
    by_cases hab : a = b <;> simp [hab]
  · simp [hb]

end Turn

section Four

theorem meetHold4_unitary (i j : Fin 4) : (meetHold4 i j)ᴴ * meetHold4 i j = 1 := by
  rw [meetHold4, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  by_cases h : side4 i x = side4 j x <;> simp [h, Complex.conj_I]

theorem meetHold4_comm_diagonal (i j : Fin 4) (f : W4 → ℂ) :
    meetHold4 i j * Matrix.diagonal f = Matrix.diagonal f * meetHold4 i j := by
  rw [meetHold4, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  ring

theorem meetHold4_keeps_the_mark (i j : Fin 4) (b : Bool) :
    meetHold4 i j * meetK4 i j b = meetK4 i j b * meetHold4 i j :=
  meetHold4_comm_diagonal i j _

theorem meetHold4_carriers : meetHold4 0 1 = APFTarget.kron qturn2 (1 : M4) := by
  ext ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩
  simp only [meetHold4, qturn2, APFTarget.kron, Matrix.diagonal_apply, Matrix.one_apply, side4, Prod.mk.injEq]
  by_cases h1 : x1 = y1 <;> by_cases h2 : x2 = y2 <;> by_cases h3 : x3 = y3 <;> by_cases h4 : x4 = y4 <;>
    simp [h1, h2, h3, h4]

theorem meetHold4_helpers : meetHold4 2 3 = APFTarget.kron (1 : M4) qturn2 := by
  ext ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩
  simp only [meetHold4, qturn2, APFTarget.kron, Matrix.diagonal_apply, Matrix.one_apply, side4, Prod.mk.injEq]
  by_cases h1 : x1 = y1 <;> by_cases h2 : x2 = y2 <;> by_cases h3 : x3 = y3 <;> by_cases h4 : x4 = y4 <;>
    simp [h1, h2, h3, h4]

theorem gf_meetHold4 (i j : Fin 4) :
    ∃ (lam : ℂ) (r : ℚ) (G : Matrix W4 W4 ℂ), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ meetHold4 i j = lam • G := by
  refine ⟨1, 1, meetHold4 i j, by simp, fun x y => ?_, by simp⟩
  by_cases hxy : x = y
  · subst hxy
    by_cases h : side4 i x = side4 j x
    · exact ⟨1, by simp only [meetHold4, Matrix.diagonal_apply_eq, if_pos h, map_one]⟩
    · exact ⟨⟨0, 1⟩, by
        simp only [meetHold4, Matrix.diagonal_apply_eq, if_neg h]
        apply Complex.ext <;> simp [GaussianInt.toComplex_def]⟩
  · exact ⟨0, by simp only [meetHold4, Matrix.diagonal_apply_ne _ hxy, map_zero]⟩

end Four

section World

variable {S : Type} {A : S → Type}

theorem jsem4H_complete (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (s : Fin 4 → S) (a : JAct4H A meets s) :
    ∑ j, ((jsem4H sem meets s a).K j)ᴴ * (jsem4H sem meets s a).K j = 1 := by
  rcases a with a | p
  · exact jsem4_complete sem meets s a
  · show ∑ _j : Fin 1, (meetHold4 p.1.1 p.1.2)ᴴ * meetHold4 p.1.1 p.1.2 = 1
    simp [meetHold4_unitary]

theorem gf_jsem4H (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (hG : ∀ s (a : A s) j, ∃ (lam : ℂ) (r : ℚ) (G : M2'), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (sem s a).K j = lam • G)
    (s : Fin 4 → S) (a : JAct4H A meets s) (j : Fin (jsem4H sem meets s a).n) :
    ∃ (lam : ℂ) (r : ℚ) (G : Matrix W4 W4 ℂ), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (jsem4H sem meets s a).K j = lam • G := by
  rcases a with a | p
  · exact gf_jsem4 sem meets hG s a j
  · exact gf_meetHold4 p.1.1 p.1.2

theorem carriersH_sum_one (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) {s0 : Fin 4 → S}
    (t : TreeM (JAct4H A meets) (jsem4H sem meets) s0) :
    ∑ q : Fin (leafNM t) × (Fin 2 × Fin 2), (readOut q.2 * leafKM t q.1 * helpersIn)ᴴ *
      (readOut q.2 * leafKM t q.1 * helpersIn) = 1 := by
  rw [Fintype.sum_prod_type]
  have e : ∀ l, ∑ h, (readOut h * leafKM t l * helpersIn)ᴴ * (readOut h * leafKM t l * helpersIn) =
      helpersInᴴ * ((leafKM t l)ᴴ * leafKM t l) * helpersIn := by
    intro l
    have e2 : ∀ h, (readOut h * leafKM t l * helpersIn)ᴴ * (readOut h * leafKM t l * helpersIn) =
        helpersInᴴ * (leafKM t l)ᴴ * ((readOut h)ᴴ * readOut h) * leafKM t l * helpersIn := by
      intro h
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [Finset.sum_congr rfl (fun h _ => e2 h), ← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum, readOut_sum,
      Matrix.mul_one, Matrix.mul_assoc helpersInᴴ]
  rw [Finset.sum_congr rfl (fun l _ => e l), ← Matrix.sum_mul, ← Matrix.mul_sum,
    leaves_sum_oneM (jsem4H_complete sem meets) t, Matrix.mul_one, helpersIn_iso]

theorem carrierKH_sum_one (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) {s : Fin 4 → S}
    (t : TreeM (JAct4H A meets) (jsem4H sem meets) s) :
    ∑ q, (carrierKH t q)ᴴ * carrierKH t q = 1 := by
  have h := carriersH_sum_one sem meets t
  rw [← h]
  refine Fintype.sum_equiv (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) corners.symm)) _ _
    (fun q => rfl)

theorem carrierKH_sum_one_corners (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) {s : Fin 4 → S}
    (t : TreeM (JAct4H A meets) (jsem4H sem meets) s) :
    ∑ q, ((carrierKH t q).submatrix corners.symm corners.symm)ᴴ *
      (carrierKH t q).submatrix corners.symm corners.symm = 1 := by
  have h := carrierKH_sum_one sem meets t
  ext k l
  have hkl := congrFun (congrFun h (corners.symm k)) (corners.symm l)
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply] at hkl ⊢
  rw [APFSib.TwoPairs.one_corners k l, ← hkl]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  exact Equiv.sum_comp corners.symm
    (fun x => star (carrierKH t q x (corners.symm k)) * carrierKH t q x (corners.symm l))

theorem gf_carrierKH (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (hG : ∀ s (a : A s) j, ∃ (lam : ℂ) (r : ℚ) (G : M2'), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ (sem s a).K j = lam • G)
    {s : Fin 4 → S} (t : TreeM (JAct4H A meets) (jsem4H sem meets) s) (q : Fin (leafNM t * 4)) :
    ∃ (lam : ℂ) (r : ℚ) (G : M4), Complex.normSq lam = r ∧
      (∀ i j, ∃ z : GaussianInt, G i j = GaussianInt.toComplex z) ∧ carrierKH t q = lam • G :=
  gf_mul _ _ (gf_mul _ _ (gf_readOut _) (gf_leafKM (gf_jsem4H sem meets hG) t _)) gf_helpersIn

/-- **Item (vi) on the joint, in the world whose meetings are held or read.** Where every branch map of the one
world is a rational-sized scalar times a Gaussian matrix, every process tree of this world acts on the two
carriers' joint, in its representation of rank four, through the carriers' maps. -/
theorem the_world_whose_meetings_are_held_acts_on_the_joint_through_the_carriers_maps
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
      (resProcsH sem meets s0) := by
  intro t
  refine ⟨leafNM t * 4, fun q => (carrierKH t q).submatrix corners.symm corners.symm, ?_, fun σ => ?_⟩
  · simp only [ct_eq4]
    exact carrierKH_sum_one_corners sem meets t
  · simp only [ct_eq4]
    exact rhoJ_kmixAct (carrierKH t) (carrierKH_sum_one sem meets t) σ
      (fun v hv q => shares_of_gform4 _ (gf_carrierKH sem meets hG t q) v hv)

end World

section Held

variable {S : Type} {A : S → Type}

theorem holdCT_leaf (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (s : Fin 4 → S)
    (h : meets (s 0) (s 1) = true) (l : Fin (leafNM (holdCT sem meets s h))) :
    leafKM (holdCT sem meets s h) l = APFTarget.kron qturn2 (1 : M4) := by
  obtain ⟨j, l', hl⟩ := leaf_stepM (isem := jsem4H sem meets) s (.inr ⟨(0, 1), by decide, h⟩) (fun _ => .done s) l
  rw [show leafKM (holdCT sem meets s h) l = _ from hl]
  show (1 : Matrix W4 W4 ℂ) * meetHold4 0 1 = _
  rw [Matrix.one_mul, meetHold4_carriers]

theorem holdCT_end (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (s : Fin 4 → S)
    (h : meets (s 0) (s 1) = true) (l : Fin (leafNM (holdCT sem meets s h))) :
    leafEndM (holdCT sem meets s h) l = s :=
  rfl

theorem holdCT_count (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (s : Fin 4 → S)
    (h : meets (s 0) (s 1) = true) : leafNM (holdCT sem meets s h) = 1 := by
  show ∑ _j : Fin 1, leafNM (TreeM.done (B := JAct4H A meets) (isem := jsem4H sem meets) s) = 1
  simp [leafNM]

theorem holdCT_product (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (s : Fin 4 → S)
    (h : meets (s 0) (s 1) = true) : APFOne.Chain.ProductLeaves (holdCT sem meets s h) :=
  fun l => ⟨qturn2, 1, holdCT_leaf sem meets s h l⟩

/-- Where the two carriers meet, the tree that holds their meeting has, from every start of the helpers, the
carriers' channel of the parity quarter turn exactly, scaled by the start's weight: no record, no other branch. -/
theorem holdCT_channel (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (s : Fin 4 → S)
    (h : meets (s 0) (s 1) = true) (w : Fin 2 × Fin 2 → ℂ) (ρ : M4) :
    APFOne.Chain.chanW (holdCT sem meets s h) w ρ = ((startWeight w : ℝ) : ℂ) • (qturn2 * ρ * qturn2ᴴ) := by
  rw [APFOne.ChainThm.chanW_of_products (holdCT sem meets s h) (fun _ => qturn2) (fun _ => 1)
    (holdCT_leaf sem meets s h) w ρ]
  simp only [Matrix.one_mulVec]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, holdCT_count, one_smul]

theorem holdCT_near (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (s : Fin 4 → S)
    (h : meets (s 0) (s 1) = true) (δ : ℝ) (hδ : 0 ≤ δ) : APFOne.Chain.NearR δ (holdCT sem meets s h) qturn2 := by
  intro w v i j
  rw [holdCT_channel, sub_self]
  simp only [Matrix.zero_apply, norm_zero]
  exact mul_nonneg (mul_nonneg hδ (APFOne.ChainThm.sw_nonneg w)) (APFOne.ChainThm.sw_nonneg v)

theorem sQ_ct_unitary : (sQᴴ)ᴴ * sQᴴ = 1 := by
  rw [Matrix.conjTranspose_conjTranspose, sQ, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext a
  fin_cases a <;> simp [Complex.conj_I]

/-- **Where the carriers meet, CZ needs no reading.** In the world whose meetings are held or read, let `Inv` hold
only where the two carriers meet, and let every one-carrier unitary on either carrier be approached, from every
situation where `Inv` holds, by trees with product leaves ending where `Inv` holds. Then every unitary on the two
carriers is approached so: CZ comes from the held meeting and two quarter turns, and no CZ tree is asked for. -/
theorem every_unitary_on_rank_four_is_approached_where_the_carriers_meet
    (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (Inv : (Fin 4 → S) → Prop)
    (hmeet : ∀ s, Inv s → meets (s 0) (s 1) = true)
    (hleft : ∀ V : M2', Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4H A meets) (jsem4H sem meets) s, APFOne.Chain.ProductLeaves t ∧
        APFOne.Chain.EndsIn Inv t ∧ APFOne.Chain.NearR δ t (APFTarget.kron V 1))
    (hright : ∀ V : M2', Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4H A meets) (jsem4H sem meets) s, APFOne.Chain.ProductLeaves t ∧
        APFOne.Chain.EndsIn Inv t ∧ APFOne.Chain.NearR δ t (APFTarget.kron 1 V))
    (Q : M4) (hQ : Qᴴ * Q = 1) (δ : ℝ) (hδ : 0 < δ) (s : Fin 4 → S) (hs : Inv s) :
    ∃ t : TreeM (JAct4H A meets) (jsem4H sem meets) s, APFOne.Chain.ProductLeaves t ∧
      APFOne.Chain.EndsIn Inv t ∧ APFOne.Chain.NearR δ t Q := by
  have hcz := (APFOne.ChainThm.chain_closure (jsem4H_complete sem meets) Inv
    {qturn2, APFTarget.kron sQᴴ 1, APFTarget.kron 1 sQᴴ} (fun g hg => ?_) czM ?_).2
  · exact APFOne.ChainThm.chain_universal (jsem4H_complete sem meets) Inv hleft hright hcz Q hQ δ hδ s hs
  · rcases hg with rfl | rfl | rfl
    · exact ⟨qturn2_unitary, fun δ' hδ' s' hs' => ⟨holdCT sem meets s' (hmeet s' hs'),
        holdCT_product sem meets s' _, fun l => by rw [holdCT_end]; exact hs',
        holdCT_near sem meets s' _ δ' hδ'.le⟩⟩
    · exact ⟨APFOne.ChainThm.kron_left_unitary _ sQ_ct_unitary, hleft _ sQ_ct_unitary⟩
    · exact ⟨APFOne.ChainThm.kron_right_unitary _ sQ_ct_unitary, hright _ sQ_ct_unitary⟩
  · rw [cz_of_qturn2]
    refine Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.subset_closure ?_) (Submonoid.subset_closure ?_))
      (Submonoid.subset_closure ?_)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)

end Held

section NoRecord

variable {S : Type} {A : S → Type}

theorem leafNM_pos (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (h2 : ∀ x (a : A x), 2 ≤ (sem x a).n)
    {s : Fin 4 → S} (t : TreeM (JAct4H A meets) (jsem4H sem meets) s) : 1 ≤ leafNM t := by
  induction t with
  | done s => exact le_refl 1
  | step s b child ih =>
    have hn : 1 ≤ (jsem4H sem meets s b).n := by
      rcases b with (⟨i, a⟩ | p) | p
      · exact le_trans (by norm_num) (h2 (s i) a)
      · show 1 ≤ 2
        norm_num
      · exact le_refl 1
    show 1 ≤ ∑ j, leafNM (child j)
    obtain ⟨m, hm⟩ : ∃ m, (jsem4H sem meets s b).n = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hn).symm⟩
    calc 1 ≤ leafNM (child ⟨0, by omega⟩) := ih _
      _ ≤ ∑ j, leafNM (child j) :=
        Finset.single_le_sum (f := fun j => leafNM (child j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

/-- **A tree that keeps no record turns nothing but phases.** Let every instrument of the one world have at least two
branches. Then every tree of the world whose meetings are held or read that has one leaf, and so keeps no record,
has a diagonal map on the four numbers' corners: it is held meetings only. -/
theorem one_leaf_trees_are_diagonal (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (h2 : ∀ x (a : A x), 2 ≤ (sem x a).n) {s : Fin 4 → S} (t : TreeM (JAct4H A meets) (jsem4H sem meets) s)
    (h1 : leafNM t = 1) (l : Fin (leafNM t)) : ∃ d : W4 → ℂ, leafKM t l = Matrix.diagonal d := by
  induction t with
  | done s => exact ⟨1, Matrix.diagonal_one.symm⟩
  | step s b child ih =>
    have hsum : ∑ j, leafNM (child j) = 1 := h1
    rcases b with (⟨i, a⟩ | p) | p
    · exfalso
      have hge : (jsem4H sem meets s (.inl (.inl ⟨i, a⟩))).n ≤ ∑ j, leafNM (child j) := by
        calc (jsem4H sem meets s (.inl (.inl ⟨i, a⟩))).n = ∑ _j : Fin (jsem4H sem meets s (.inl (.inl ⟨i, a⟩))).n, 1 := by
              simp
          _ ≤ ∑ j, leafNM (child j) := Finset.sum_le_sum (fun j _ => leafNM_pos sem meets h2 (child j))
      have h2' : 2 ≤ (jsem4H sem meets s (.inl (.inl ⟨i, a⟩))).n := h2 (s i) a
      omega
    · exfalso
      have hge : (jsem4H sem meets s (.inl (.inr p))).n ≤ ∑ j, leafNM (child j) := by
        calc (jsem4H sem meets s (.inl (.inr p))).n = ∑ _j : Fin (jsem4H sem meets s (.inl (.inr p))).n, 1 := by
              simp
          _ ≤ ∑ j, leafNM (child j) := Finset.sum_le_sum (fun j _ => leafNM_pos sem meets h2 (child j))
      have h2' : (jsem4H sem meets s (.inl (.inr p))).n = 2 := rfl
      omega
    · obtain ⟨j, l', hl⟩ := leaf_stepM (isem := jsem4H sem meets) s (.inr p) child l
      rw [hl]
      have hj : leafNM (child j) = 1 := by
        have e : ∑ j', leafNM (child j') = leafNM (child j) := by
          refine Finset.sum_eq_single j (fun j' _ hj' => ?_) (fun hj' => absurd (Finset.mem_univ j) hj')
          exact absurd (Subsingleton.elim (α := Fin 1) j' j) hj'
        rw [← e]
        exact hsum
      obtain ⟨d, hd⟩ := ih j hj l'
      refine ⟨fun x => d x * (if side4 p.1.1 x = side4 p.1.2 x then 1 else Complex.I), ?_⟩
      rw [hd]
      show Matrix.diagonal d * meetHold4 p.1.1 p.1.2 = _
      rw [meetHold4, Matrix.diagonal_mul_diagonal]

theorem carrier_of_diagonal (D : W4 → ℂ) (h : Fin 2 × Fin 2) :
    readOut h * Matrix.diagonal D * helpersIn = Matrix.diagonal fun y => D (y, h) / 2 := by
  ext y y'
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  rw [Finset.sum_eq_single (y, h)]
  · simp only [readOut, helpersIn, resIn, Matrix.of_apply, and_self, if_true, one_mul, Matrix.diagonal_apply]
    by_cases hy : y = y'
    · subst hy
      simp
      ring
    · simp [hy]
  · intro w _ hw
    have : ¬ (w.1 = y ∧ w.2 = h) := fun hc => hw (Prod.ext hc.1 hc.2)
    simp [readOut, this]
  · intro hx
    exact absurd (Finset.mem_univ _) hx

/-- **Nothing that keeps no record mixes the carriers' sides.** Under the same hypothesis, every carriers' map of a
one-leaf tree is diagonal on the carriers' corners: it can turn phases, and it never moves weight from one side of
either carrier to the other. -/
theorem a_tree_that_keeps_no_record_never_mixes_the_carriers_sides (sem : ∀ s, A s → Inst S)
    (meets : S → S → Bool) (h2 : ∀ x (a : A x), 2 ≤ (sem x a).n) {s : Fin 4 → S}
    (t : TreeM (JAct4H A meets) (jsem4H sem meets) s) (h1 : leafNM t = 1) (q : Fin (leafNM t * 4)) :
    ∃ d : Fin 2 × Fin 2 → ℂ, carrierKH t q = Matrix.diagonal d := by
  obtain ⟨D, hD⟩ := one_leaf_trees_are_diagonal sem meets h2 t h1 (finProdFinEquiv.symm q).1
  refine ⟨fun y => D (y, corners.symm (finProdFinEquiv.symm q).2) / 2, ?_⟩
  rw [carrierKH, hD, carrier_of_diagonal]

/-- For the one world: each of its four instruments has at least two branches at every situation (the clean gadget
four, the x-reading eight, the quarter word thirty-two, the weak gadget four). -/
theorem the_one_worlds_instruments_have_two_branches
    (sem : (s : APFSib.WorldInst.Sit) → Fin 4 → Inst APFSib.WorldInst.Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : APFSib.WorldInst.RawInst APFSib.WorldInst.Sit) =
      APFSib.WorldJoin.worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : APFSib.WorldInst.RawInst APFSib.WorldInst.Sit) =
      APFSib.WorldJoin.worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : APFSib.WorldInst.RawInst APFSib.WorldInst.Sit) =
      APFOne.QuarterRaw.quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : APFSib.WorldInst.RawInst APFSib.WorldInst.Sit) =
      APFSib.WeakGadget.worldWeak s) :
    ∀ x (a : Fin 4), 2 ≤ (sem x a).n := by
  intro x a
  fin_cases a
  · have e := congrArg APFSib.WorldInst.RawInst.n (h0 x)
    have e4 : (APFSib.WorldJoin.worldGadget x).n = 4 := by
      unfold APFSib.WorldJoin.worldGadget
      split <;> rfl
    simp only at e
    show 2 ≤ (sem x 0).n
    omega
  · have e := congrArg APFSib.WorldInst.RawInst.n (h1 x)
    have e8 : (APFSib.WorldJoin.worldXread x).n = 8 := by
      unfold APFSib.WorldJoin.worldXread
      split <;> rfl
    simp only at e
    show 2 ≤ (sem x 1).n
    omega
  · have e := congrArg APFSib.WorldInst.RawInst.n (h2 x)
    have e32 : (APFOne.QuarterRaw.quarterRaw x).n = 32 := rfl
    simp only at e
    show 2 ≤ (sem x 2).n
    omega
  · have e := congrArg APFSib.WorldInst.RawInst.n (h3 x)
    have e4 : (APFSib.WeakGadget.worldWeak x).n = 4 := by
      unfold APFSib.WeakGadget.worldWeak
      split <;> rfl
    simp only at e
    show 2 ≤ (sem x 3).n
    omega

end NoRecord

end APFSib.HoldWorldThm
