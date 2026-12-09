/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 328, 2026-12-01; not gated, not reviewed)
name: APFOne_for_the_one_world_given_the_register_carrier_CZs_the_register_read_after_a_tree_near_the_steered_turn_gives_the_carriers_any_diagonal_pair_as_an_instrument
title: For the one world, given trees near the register's CZs with the carriers, the register read after a tree
 near the steered turn gives the carriers any diagonal pair as an instrument
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-01 10:17 Pacific: "proceed". This seat's MSG_344 (10:12), item 6's
 second half. Sib's NOTE of 2026-11-30 21:11, section 3. This pass's row for all instruments. Row 236 (pass 326:
 steer, regTurn, ryM, steerGates, prepReg, readReg, read_steer, steer_in_closure, steerGates_unitary,
 ryM_unitary), row 233 (pass 325: for_the_one_world_every_turn_of_the_register_is_approached), row 232 (pass 324:
 the_three_held_and_one_helper). Row 167 (pass 302: APFOne.Core.tuple_laws_and_a_weak_reading_hold_every_POVM).
 Sib's labelled trees of the four shapes (APFSib.Tuple:
 labelled_trees_approach_a_family_meeting_the_tuple_laws_and_the_weak_law, small_entries), her M4 (APFSib.WorldClosure: world_weak_has_the_weak_shape), her weak gadget
 (worldWeak, worldWeak_eq), her effect clause on rank four (gadget_eff_shape_raw, xread_eff_shape_raw,
 quarter_eff_shape_raw), her jsem4_complete and joint_effect_of_a_labelled_tree.
status: PROVED, for every sem whose instruments 0 to 3 are the one world's clean gadget, x-reading, quarter word
 and weak gadget, every rule of meeting and every Inv kept when the register moves to a place of the same parity;
 conditional on trees near the register's CZ with each carrier (hcz, as in row 236).
statement: in words. D_o is diag(cos θ) for answer 0 and diag(sin θ) for answer 1, over the carriers' corners.
 1. (weak_shape_raw) An instrument equal to the world's weak gadget has its weak shape.
 2. (single_PCf, single_sum) The two corner projectors of one number are a measurement.
 3. (the_register_reading) At every situation of one number and for every η above nought, a labelled tree of the
    four instruments with two answers has each answer's effect at most η from that corner's projector, entry by
    entry.
 4. (regTurn_Pm, kron_single_read, diag_ct, the_target) The register at a half on each side, turned by minus a
    quarter of π, is √2/2 times the register at its first corner; F beside a corner projector is the register's
    reading at that corner around F; so twice Pᴴ Qᴴ (F beside the projector) Q P is D_o F D_o, for Q the steered
    turn after that turn.
 5. (the last theorem) Given hcz, for every θ, every ε above nought and every s where Inv holds: a tree t from s with
    leaves on the three held beside helper 3, ending where Inv holds, and at every situation a labelled tree of
    readings of the register, with effects G at most ε from the corners' projectors, such that for every F on the
    carriers the sum over t's leaves of Kᴴ ((F beside 1) times G o where the leaf ends) K, between the helpers'
    start, is at most ε Σ|F| from D_o F D_o; and the joint fragment's effect of the graft, at answer o, is at most
    ε from D_o D_o, entry by entry.
note: The register is not read by the x-reading alone: its axis is set by the register's situation where t ends,
 and t does not fix that. It is read by labelled trees of one number that come near the corners' projectors from
 every situation (row 167 with Sib's M1 and M4). Their maps on the register are not controlled, only their effects;
 the carriers' instrument does not need more. It is stated, as rows 233, 236 and 239 are, for the world whose
 meetings are read. Not said: trees near the CZs (items 2 and 3, Sib's); the measurement clause (item 7). No lane.
 No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No
 claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_a_tree_near_a_map_on_the_three_held_then_readings_of_the_register_near_its_corners_give_the_carriers_that_maps_instrument_and_a_labelled_tree_runs_on_one_number
import Theorems.Thm_APFSib_the_one_worlds_clean_gadget_x_reading_quarter_word_and_weak_gadget_give_the_fragment_of_labelled_trees_a_sound_representation_meeting_the_closure_reading_measurements_included
import Theorems.Thm_APFSib_for_the_one_world_where_the_carriers_share_a_parity_every_positive_contraction_on_rank_four_is_near_an_effect_of_the_joint_with_meetings_read_and_with_meetings_held_or_read

set_option autoImplicit false

open Matrix APFOne.Split APFOne.Steer APFSib.MTree APFSib.CZResource APFSib.ResWorld APFSib.Fragment
  APFSib.LabelTree APFSib.Steering APFSib.Tuple APFOne.Chain APFSib.JointFrag

namespace APFOne.InstrOneWorldThm
open APFSib.ResWorldThm APFOne.SplitThm APFSib.LabelTreeThm APFOne.InstrThm APFOne.SteerThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw

theorem weak_shape_raw (s : Sit) (R : RawInst Sit) (hR : R = APFSib.WeakGadget.worldWeak s) :
    ∃ (w' : Fin R.n → ℝ) (θ : Fin R.n → ℂ) (b : Fin R.n → Bool), (∀ j, 0 ≤ w' j) ∧ (∀ j, ‖θ j‖ = 1) ∧
      ∑ j, (if b j then w' j else 0) = 1 ∧ ∑ j, (if b j then 0 else w' j) = 1 ∧
      ∀ j F, (R.K j)ᴴ * F * R.K j =
        ((w' j : ℝ) : ℂ) • ((D (θ j) * wk (1 / 3) (b j))ᴴ * F * (D (θ j) * wk (1 / 3) (b j))) := by
  subst hR
  rw [APFSib.WeakGadget.worldWeak_eq]
  exact APFSib.WorldClosure.world_weak_has_the_weak_shape s

theorem single_PCf (o : Fin 2) : PCf (Matrix.single o o (1 : ℂ)) := by
  intro x
  fin_cases o <;> simp [form, nsq, Fin.sum_univ_two, Complex.normSq_apply] <;>
    refine ⟨by ring, by nlinarith [sq_nonneg (x 0).re, sq_nonneg (x 0).im, sq_nonneg (x 1).re, sq_nonneg (x 1).im],
      by nlinarith [sq_nonneg (x 0).re, sq_nonneg (x 0).im, sq_nonneg (x 1).re, sq_nonneg (x 1).im]⟩

theorem single_sum : ∑ o : Fin 2, Matrix.single o o (1 : ℂ) = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]

theorem the_register_reading (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (x : Sit) (η : ℝ) (hη : 0 < η) :
    ∃ L : APFSib.Measure.LTree (fun _ => Fin 4) sem 2 x,
      ∀ o a b, ‖(eff (APFSib.Measure.yesAt o L) - Matrix.single o o (1 : ℂ)) a b‖ ≤ η := by
  obtain ⟨⟨L⟩, hWk⟩ := labelled_trees_approach_a_family_meeting_the_tuple_laws_and_the_weak_law (sem := sem) 2
    (2 / 3) (by norm_num) (1 / 3) (by norm_num) (by norm_num)
    (fun s => by
      obtain ⟨w, u, j0, hh⟩ := APFSib.OneWorldEffThm.gadget_eff_shape_raw s _ (h0 s)
      exact ⟨0, w, u, j0, hh⟩)
    (fun s => by
      obtain ⟨v, wR, pos, xx, hh⟩ := APFSib.OneWorldEffThm.xread_eff_shape_raw s _ (h1 s)
      exact ⟨1, v, wR, pos, xx, hh⟩)
    (fun s => by
      obtain ⟨m, m', e, Qm, wS, α, β, wM, Wm, hh⟩ := APFSib.OneWorldEffThm.quarter_eff_shape_raw s _ (h2 s)
      exact ⟨2, m, m', e, Qm, wS, α, β, wM, Wm, hh⟩)
    (fun s => by
      obtain ⟨w', θ, b, hh⟩ := weak_shape_raw s _ (h3 s)
      exact ⟨3, w', θ, b, hh⟩)
  have hmem := APFOne.Core.tuple_laws_and_a_weak_reading_hold_every_POVM L (1 / 3) le_rfl (by norm_num)
    (by norm_num) hWk x (fun o => Matrix.single o o (1 : ℂ)) (fun o => single_PCf o) single_sum
  obtain ⟨G, ⟨t, rfl⟩, hG⟩ := hmem (η / 2) (by linarith)
  exact ⟨t, fun o a b => (small_entries (hG o) a b).trans (by linarith)⟩

theorem regTurn_Pm : regTurn (-(Real.pi / 4)) *
    (Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c then (1 / 2 : ℂ) else 0) =
    ((Real.sqrt 2 / 2 : ℝ) : ℂ) • prepReg := by
  ext ⟨a, r⟩ c
  simp only [regTurn, APFTarget.kron, ryM, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, prepReg,
    Fintype.sum_prod_type, Matrix.one_apply, smul_eq_mul, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  rcases a with ⟨a1, a2⟩
  rcases c with ⟨c1, c2⟩
  fin_cases r <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases c1 <;> fin_cases c2 <;> simp [Fin.sum_univ_two] <;>
    ring

theorem kron_single_read (F : M4) (o : Fin 2) :
    APFTarget.kron F (Matrix.single o o (1 : ℂ)) = (readReg o)ᴴ * F * readReg o := by
  ext ⟨a, r⟩ ⟨a', r'⟩
  simp only [APFTarget.kron, Matrix.mul_apply, Matrix.conjTranspose_apply, readReg, Matrix.of_apply,
    Matrix.single_apply]
  fin_cases r <;> fin_cases r' <;> fin_cases o <;> simp

theorem diag_ct (d : Fin 2 × Fin 2 → ℝ) :
    (Matrix.diagonal fun p => ((d p : ℝ) : ℂ))ᴴ = Matrix.diagonal fun p => ((d p : ℝ) : ℂ) := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext p
  simp

theorem the_target (θ : Fin 2 × Fin 2 → ℝ) (F : M4) (o : Fin 2) :
    ((2 : ℝ) : ℂ) •
        ((Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c then (1 / 2 : ℂ) else 0)ᴴ *
          ((steer θ * regTurn (-(Real.pi / 4)))ᴴ * APFTarget.kron F (Matrix.single o o (1 : ℂ)) *
            (steer θ * regTurn (-(Real.pi / 4)))) *
          (Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c then (1 / 2 : ℂ) else 0)) =
      (Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ) else ((Real.sin (θ p) : ℝ) : ℂ)) * F *
        (Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ) else ((Real.sin (θ p) : ℝ) : ℂ)) := by
  set Pm : Matrix W8 (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c then (1 / 2 : ℂ) else 0 with hPm
  have e1 : Pmᴴ * ((steer θ * regTurn (-(Real.pi / 4)))ᴴ * APFTarget.kron F (Matrix.single o o (1 : ℂ)) *
      (steer θ * regTurn (-(Real.pi / 4)))) * Pm =
      (steer θ * (regTurn (-(Real.pi / 4)) * Pm))ᴴ * APFTarget.kron F (Matrix.single o o (1 : ℂ)) *
        (steer θ * (regTurn (-(Real.pi / 4)) * Pm)) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hD := read_steer θ o
  have hDc : (Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ) else ((Real.sin (θ p) : ℝ) : ℂ))ᴴ =
      Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ) else ((Real.sin (θ p) : ℝ) : ℂ) := by
    by_cases h : o = 0
    · simp only [h, if_true]; exact diag_ct _
    · simp only [h, if_false]; exact diag_ct _
  have hs2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul]
    have : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linear_combination h2 / 4
    rw [this]; push_cast; ring
  have e3 : steer θ * (regTurn (-(Real.pi / 4)) * Pm) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (steer θ * prepReg) := by
    rw [regTurn_Pm, Matrix.mul_smul]
  have e2 : (steer θ * prepReg)ᴴ * ((readReg o)ᴴ * F * readReg o) * (steer θ * prepReg) =
      (readReg o * steer θ * prepReg)ᴴ * F * (readReg o * steer θ * prepReg) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hst : star (((Real.sqrt 2 / 2 : ℝ) : ℂ)) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [e1, e3, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    kron_single_read, e2, hD, hDc, smul_smul, hst, mul_assoc, hs2]
  norm_num

theorem for_the_one_world_given_the_register_carrier_CZs_the_register_read_after_a_tree_near_the_steered_turn_is_near_the_instrument
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (meets : Sit → Sit → Bool) (Inv : (Fin 4 → Sit) → Prop)
    (hInv : ∀ (s : Fin 4 → Sit) (y : Sit), APFOne.Parity.par y.2.2 = APFOne.Parity.par (s 2).2.2 → Inv s →
      Inv (Function.update s 2 y))
    (hcz : ∀ i : Fin 2, ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → Sit, Inv s →
      ∃ t : TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s,
        ProductLeavesS split3 t ∧ EndsIn Inv t ∧ NearS split3 δ t (czR i))
    (θ : Fin 2 × Fin 2 → ℝ) (ε : ℝ) (hε : 0 < ε) (s : Fin 4 → Sit) (hs : Inv s) :
    ∃ (t : TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s)
      (f : ∀ s' : Fin 4 → Sit, LTreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) 2 s')
      (G : (Fin 4 → Sit) → Fin 2 → M2'),
      ProductLeavesS split3 t ∧ EndsIn Inv t ∧ (∀ s' o, fullEff (f s') o = onWay4 2 (G s' o)) ∧
      (∀ s' o a b, ‖(G s' o - Matrix.single o o (1 : ℂ)) a b‖ ≤ ε) ∧
      (∀ (F : M4) (o : Fin 2) (c c' : Fin 2 × Fin 2),
        ‖(helpersInᴴ * (∑ l, (leafKM t l)ᴴ * (APFTarget.kron F 1 * onWay4 2 (G (leafEndM t l) o)) * leafKM t l) *
            helpersIn -
          (Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ) else ((Real.sin (θ p) : ℝ) : ℂ)) * F *
            (Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ) else ((Real.sin (θ p) : ℝ) : ℂ)) :
            M4) c c'‖ ≤ ε * ∑ a, ∑ b, ‖F a b‖) ∧
      (∀ (o : Fin 2) (c c' : Fin 2 × Fin 2),
        ‖(jointEffOp (bare (graftL t f)) (fun l => decide (labelOf (graftL t f) l = o)) -
          (Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ) else ((Real.sin (θ p) : ℝ) : ℂ)) *
            (Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ) else ((Real.sin (θ p) : ℝ) : ℂ)) :
            M4) c c'‖ ≤ ε) := by
  have hc := fun s b => APFSib.ResWorldThm.jsem4_complete sem meets s b
  have hQ : steer θ * regTurn (-(Real.pi / 4)) ∈ Submonoid.closure steerGates :=
    Submonoid.mul_mem _ (steer_in_closure θ) (Submonoid.subset_closure (Or.inr (Or.inr ⟨_, rfl⟩)))
  obtain ⟨t, hprod, hends, ht⟩ := APFOne.SplitThm.the_three_held_and_one_helper hc Inv steerGates
    (fun g hg => ⟨steerGates_unitary g hg, fun δ hδ s hs => by
      rcases hg with rfl | rfl | ⟨φ, rfl⟩
      · exact hcz 0 δ hδ s hs
      · exact hcz 1 δ hδ s hs
      · exact APFOne.RegisterThm.for_the_one_world_every_turn_of_the_register_is_approached sem h0 h2 meets Inv
          hInv (ryM φ) (ryM_unitary φ) δ hδ s hs⟩)
    (steer θ * regTurn (-(Real.pi / 4))) hQ (ε / 16) (by positivity) s hs
  have hf : ∀ s' : Fin 4 → Sit, ∃ T : LTreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) 2 s',
      ∃ Gs : Fin 2 → M2', (∀ o, fullEff T o = onWay4 2 (Gs o)) ∧
        ∀ o a b, ‖(Gs o - Matrix.single o o (1 : ℂ)) a b‖ ≤ ε / 256 := by
    intro s'
    obtain ⟨L, hL⟩ := the_register_reading sem h0 h1 h2 h3 (s' 2) (ε / 256) (by positivity)
    obtain ⟨T, hT⟩ := lift_labelled sem meets 2 L s' rfl
    exact ⟨T, fun o => eff (APFSib.Measure.yesAt o L), hT, hL⟩
  choose f G hfG hGn using hf
  refine ⟨t, f, G, hprod, hends, hfG, fun s' o a b => (hGn s' o a b).trans (by linarith), fun F o c c' => ?_,
    fun o c c' => ?_⟩
  · have h := the_instrument_through_trees hc t _ (ε / 16) ht G (ε / 256) (by positivity) o
      (fun s' a b => hGn s' o a b) F c c'
    rw [the_target θ F o] at h
    have hnF : 0 ≤ ∑ a, ∑ b, ‖F a b‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine h.trans ?_
    nlinarith
  · rw [joint_effect_of_a_labelled_tree]
    have h := the_effects_through_trees hc t _ (ε / 16) ht f G hfG (ε / 256) (by positivity) o o
      (fun s' a b => hGn s' o a b) c c'
    rw [the_target θ 1 o, Matrix.mul_one] at h
    refine h.trans ?_
    linarith

end APFOne.InstrOneWorldThm
