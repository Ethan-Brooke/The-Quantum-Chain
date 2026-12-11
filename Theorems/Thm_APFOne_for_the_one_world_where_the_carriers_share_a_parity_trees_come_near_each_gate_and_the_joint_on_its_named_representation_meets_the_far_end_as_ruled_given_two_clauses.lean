/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 319, 2026-11-30; not gated, not reviewed)
name: APFOne_for_the_one_world_where_the_carriers_share_a_parity_trees_come_near_each_gate_and_the_joint_on_its_named_representation_meets_the_far_end_as_ruled_given_two_clauses
title: For the one world, where the carriers share a parity: trees come near each gate; and the joint, on its named
 representation, meets the far end as ruled given two clauses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 19:52 Pacific: "Proceed", after this seat's offer to start the
 assembly on rank four. Sib's MSG_323 (19:44): the assembly is this seat's. Amendment F, item 4. Row 194 (pass 312:
 rhoJ_near_unitary, the representation of row 191 written out); row 197 (pass 313: gates_on_one_carrier,
 restricted_keeps_parity, the gadget and quarter word alone come near every unitary); row 199 (pass 314: the
 x-reading's corners on unit axes); rows 196, 200 and 204 (Sib: the corrections near their mark, the retries are the
 chaining's CZ gate); row 213 (Sib, 18:52: run_exists, make_level, prep_final, form_fin, the steps of her main
 theorem, carried here with the walk home in place of its hypothesis; the held world's representation and
 rhoJ_near_unitary_of_the_held_world); row 214 (pass 318: the walk home); pass 315's FrameThm world_hG.
status: THEOREMS, from the files named.
statement:
 1. the_one_worlds_gate_trees: for every sem whose instruments 0, 1 and 2 are the one world's clean gadget,
    x-reading and quarter word, under oneWorldMeets, from every start where the two carriers' places share a parity:
    for every unitary V and δ above nought, a tree with product leaves, ending where the carriers share a parity, is
    NearR δ to V ⊗ 1, and another to 1 ⊗ V; and for every δ above nought, one is NearR δ to CZ.
 2. the_joint_fragment_meets_the_far_end_as_ruled_given_its_effect_and_measurement_clauses: for such a sem with
    instrument 3 the weak gadget, at every s0 whose carriers share a parity, on the representation rows 191 and 194
    build (rank four, rhoJ for states, each effect's jointEffOp read on the corners): given the effect clause and the
    measurement clause of the closure reading on that representation, the joint fragment of the world whose
    meetings are read meets StrongTargetAsRuled.
 3. the_held_worlds_joint_fragment_meets_the_far_end_as_ruled_given_its_effect_and_measurement_clauses: the same for
    the world whose meetings are held or read, on its representation (jointEffOpH read on the corners).
note: The two clauses are hypotheses here, stated on the named effect maps, and are not discharged; they are Sib's
 (her NOTE of 11:09, items 3 and 4). Item (vi), the state clause and KProcessUnitary are proved here on that same
 representation. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_for_the_one_world_where_the_carriers_share_a_parity_the_joint_fragment_meets_KProcessUnitary_on_rank_four_with_meetings_read_and_with_meetings_held_or_read

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm APFSib.CZResource APFSib.ResRetry
  APFSib.HelperProg APFSib.HelperProgThm APFSib.PrepProg APFSib.ProgThm APFSib.MakeProg APFSib.DeliverThm
  APFSib.PrepThm APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw APFOne.Reach APFOne.Parity
  APFPaper6.MarkGrid APFPaper6.TurnRule3 APFSib.WalkHomeThm APFSib.JointFrag APFSib.JointBridge APFOne.Chain
  APFSib.HoldWorld APFSib.HoldWorldThm APFSib.JointFragH APFSib.JointFragHThm

namespace APFOne.JointFarEnd

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

section Gates

/-- **The one world's gate trees.** For a sem whose instruments are the one world's clean gadget, x-reading and
quarter word, under the meeting rule of one place and one context, from every start where the carriers share a
parity: trees with product leaves, ending where the carriers share a parity, come near V ⊗ 1, 1 ⊗ V and CZ. -/
theorem the_one_worlds_gate_trees (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) :
    (∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → Sit,
      par (s 0).2.2 = par (s 1).2.2 →
      ∃ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s, ProductLeaves t ∧
        EndsIn (fun s : Fin 4 → Sit => par (s 0).2.2 = par (s 1).2.2) t ∧ NearR δ t (APFTarget.kron V 1)) ∧
    (∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → Sit,
      par (s 0).2.2 = par (s 1).2.2 →
      ∃ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s, ProductLeaves t ∧
        EndsIn (fun s : Fin 4 → Sit => par (s 0).2.2 = par (s 1).2.2) t ∧ NearR δ t (APFTarget.kron 1 V)) ∧
    (∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → Sit, par (s 0).2.2 = par (s 1).2.2 →
      ∃ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s, ProductLeaves t ∧
        EndsIn (fun s : Fin 4 → Sit => par (s 0).2.2 = par (s 1).2.2) t ∧ NearR δ t czM) := by
  obtain ⟨hl, hr⟩ := APFOne.LiftThm.gates_on_one_carrier sem oneWorldMeets
    (fun _ b => bif b then (2 : Fin 4) else 0)
    (fun s : Fin 4 → Sit => par (s 0).2.2 = par (s 1).2.2)
    (fun s b j hs => by
      show par ((Function.update s 0 _) 0).2.2 = par ((Function.update s 0 _) 1).2.2
      rw [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
        APFOne.LiftThm.restricted_keeps_parity sem h0 h2 (s 0) b j]
      exact hs)
    (fun s b j hs => by
      show par ((Function.update s 1 _) 0).2.2 = par ((Function.update s 1 _) 1).2.2
      rw [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
        APFOne.LiftThm.restricted_keeps_parity sem h0 h2 (s 1) b j]
      exact hs)
    (fun x V hV ε hε => APFOne.LiftThm.the_gadget_and_quarter_word_alone_come_near_every_unitary sem h0 h2 x V hV ε hε)
  refine ⟨hl, hr, ?_⟩
  obtain ⟨rdSide, axis, hc, hax⟩ := APFOne.ReadAxisThm.the_x_reading_leaves_a_corner_read_on_a_unit_axis sem h1
  have hrd : ∀ (x : Sit) (j : Fin (sem x ((fun _ => (1 : Fin 4)) x)).n), ∃ (κ : ℂ) (y : Fin 2 → ℂ),
      (sem x ((fun _ => (1 : Fin 4)) x)).K j = κ • Matrix.vecMulVec y (rowAxis (rdSide x j) (axis x)) :=
    fun x j => by
      obtain ⟨κ, h⟩ := hc x j
      exact ⟨κ, _, h⟩
  choose ηa Wa hA using fun c P => APFOne.HomeThm.the_walk_home sem h1 h2 oneWorldMeets 2 (Or.inl rfl) c P
  choose ηb Wb hB using fun c P => APFOne.HomeThm.the_walk_home sem h1 h2 oneWorldMeets 3 (Or.inr rfl) c P
  obtain ⟨run, hrun⟩ := run_exists
  choose wM hwM0 hwMF hwMpos using fun s' => make_level sem h1 h2 run hrun s'
  obtain ⟨q, hq0, hq1, hfin⟩ := prep_final sem Wa Wb ηa ηb hA hB _ wM hwM0 hwMF hwMpos
  have hprep : ∀ s : Fin 4 → Sit, ∃ w : ℝ,
      FinalOn (prepP sem (fun s => Wa (beside (s 0)).1 (beside (s 0)).2) (fun s => Wb (beside (s 0)).1 (beside (s 0)).2)
        (fun s' => run (s' 2) (s' 0)) (fun s' => run (s' 3) (s' 1))) s w (fun _ => True) ∧
      (par (s 0).2.2 = par (s 1).2.2 → q (s 0) (s 1) ≤ w) := hfin
  choose w hFw hqw using hprep
  unfold FinalOn at hFw
  choose ι inst tag endS K hF hE hS hWt using hFw
  let _ : ∀ s, Fintype (ι s) := inst
  obtain ⟨hsum, hleaf⟩ := form_fin (prepP sem (fun s => Wa (beside (s 0)).1 (beside (s 0)).2)
    (fun s => Wb (beside (s 0)).1 (beside (s 0)).2) (fun s' => run (s' 2) (s' 0)) (fun s' => run (s' 3) (s' 1)))
    ι tag endS K hF
  have hsucc : ∀ (s : Fin 4 → Sit) (p : Fin (Fintype.card (ι s))) (h : (Fin 2 → ℂ) × (Fin 2 → ℂ)),
      tag s ((Fintype.equivFin (ι s)).symm p) = some h → (∀ x, ‖h.1 x‖ = 1) ∧ (∀ y, ‖h.2 y‖ = 1) ∧
        ∀ v : Fin 2 × Fin 2 → ℂ, ∃ c : ℂ, K s ((Fintype.equivFin (ι s)).symm p) *ᵥ v = c • flatRes h.1 h.2 :=
    fun s p h hh => by
      obtain ⟨a, b, c⟩ := hS s _ h hh
      exact ⟨a, b, fun v => c v trivial⟩
  have hkeep : ∀ (s : Fin 4 → Sit) (p : Fin (Fintype.card (ι s))),
      endS s ((Fintype.equivFin (ι s)).symm p) 0 = s 0 ∧ endS s ((Fintype.equivFin (ι s)).symm p) 1 = s 1 :=
    fun s p => hE s _
  have hq : ∀ s : Fin 4 → Sit, par (s 0).2.2 = par (s 1).2.2 → ∀ v : Fin 2 × Fin 2 → ℂ,
      ∑ p : Fin (Fintype.card (ι s)), (if (tag s ((Fintype.equivFin (ι s)).symm p)).isSome = true ∧
          oneWorldMeets (endS s ((Fintype.equivFin (ι s)).symm p) 0) (endS s ((Fintype.equivFin (ι s)).symm p) 2) = true ∧
          oneWorldMeets (endS s ((Fintype.equivFin (ι s)).symm p) 1) (endS s ((Fintype.equivFin (ι s)).symm p) 3) = true
        then 0 else startWeight (K s ((Fintype.equivFin (ι s)).symm p) *ᵥ v)) ≤
        (1 - q (s 0) (s 1)) * startWeight v := by
    intro s hs v
    have hcomp : ∑ p : Fin (Fintype.card (ι s)), (K s ((Fintype.equivFin (ι s)).symm p))ᴴ *
        K s ((Fintype.equivFin (ι s)).symm p) = 1 := by
      rw [← the_maps_of_a_forms_paths_have_squares_summing_to_one _ s (ι s) (tag s) (endS s) (K s) (hF s)]
      exact Fintype.sum_equiv (Fintype.equivFin (ι s)).symm _ _ (fun _ => rfl)
    have htot := APFSib.MakeWeightThm.sw_complete (fun p : Fin (Fintype.card (ι s)) =>
      K s ((Fintype.equivFin (ι s)).symm p)) hcomp v
    have hgood : q (s 0) (s 1) * startWeight v ≤
        ∑ p : Fin (Fintype.card (ι s)), (if (tag s ((Fintype.equivFin (ι s)).symm p)).isSome = true ∧
          oneWorldMeets (endS s ((Fintype.equivFin (ι s)).symm p) 0) (endS s ((Fintype.equivFin (ι s)).symm p) 2) = true ∧
          oneWorldMeets (endS s ((Fintype.equivFin (ι s)).symm p) 1) (endS s ((Fintype.equivFin (ι s)).symm p) 3) = true
        then startWeight (K s ((Fintype.equivFin (ι s)).symm p) *ᵥ v) else 0) := by
      refine le_trans (mul_le_mul_of_nonneg_right (hqw s hs) (APFOne.ChainThm.sw_nonneg v)) ?_
      refine le_of_le_of_eq (hWt s v trivial) ?_
      exact (Fintype.sum_equiv (Fintype.equivFin (ι s)).symm _ _ (fun _ => rfl)).symm
    have hsplit : ∑ p : Fin (Fintype.card (ι s)), (if (tag s ((Fintype.equivFin (ι s)).symm p)).isSome = true ∧
          oneWorldMeets (endS s ((Fintype.equivFin (ι s)).symm p) 0) (endS s ((Fintype.equivFin (ι s)).symm p) 2) = true ∧
          oneWorldMeets (endS s ((Fintype.equivFin (ι s)).symm p) 1) (endS s ((Fintype.equivFin (ι s)).symm p) 3) = true
        then 0 else startWeight (K s ((Fintype.equivFin (ι s)).symm p) *ᵥ v)) =
        ∑ p : Fin (Fintype.card (ι s)), startWeight (K s ((Fintype.equivFin (ι s)).symm p) *ᵥ v) -
        ∑ p : Fin (Fintype.card (ι s)), (if (tag s ((Fintype.equivFin (ι s)).symm p)).isSome = true ∧
          oneWorldMeets (endS s ((Fintype.equivFin (ι s)).symm p) 0) (endS s ((Fintype.equivFin (ι s)).symm p) 2) = true ∧
          oneWorldMeets (endS s ((Fintype.equivFin (ι s)).symm p) 1) (endS s ((Fintype.equivFin (ι s)).symm p) 3) = true
        then startWeight (K s ((Fintype.equivFin (ι s)).symm p) *ᵥ v) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      split_ifs <;> ring
    rw [hsplit, htot]
    linarith
  exact APFSib.PhaseTryCarThm.the_retries_whose_prep_has_a_chance_set_by_the_carriers_are_the_chainings_CZ_gate sem
    oneWorldMeets _ (fun _ => 1) rdSide axis hrd hax
    (fun s : Fin 4 → Sit => par (s 0).2.2 = par (s 1).2.2)
    (fun s s' e0 e1 hs => by show par (s' 0).2.2 = par (s' 1).2.2; rw [← e0, ← e1]; exact hs)
    (fun s => Fintype.card (ι s)) (fun s p => tag s ((Fintype.equivFin (ι s)).symm p))
    (fun s p => endS s ((Fintype.equivFin (ι s)).symm p)) (fun s p => K s ((Fintype.equivFin (ι s)).symm p))
    hsum hleaf hsucc q hq0 hq1 hq hkeep
    (fun s hs p => by
      show par (endS s ((Fintype.equivFin (ι s)).symm p) 0).2.2 = par (endS s ((Fintype.equivFin (ι s)).symm p) 1).2.2
      rw [(hkeep s p).1, (hkeep s p).2]
      exact hs)
    (fun δ' hδ' => APFSib.PhaseTryThm.for_the_one_world_phase_corrections_near_their_mark sem h0 h2 oneWorldMeets δ' hδ')

end Gates

section Read

/-- **The joint fragment on its named representation.** On the representation rows 191 and 194 build (rhoJ for
states, each effect's jointEffOp read on the corners), at every s0 whose carriers share a parity: given the effect
and measurement clauses on that representation, the far end as ruled holds. -/
theorem the_joint_fragment_meets_the_far_end_as_ruled_given_its_effect_and_measurement_clauses
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (s0 : Fin 4 → Sit) (hs0 : par (s0 0).2.2 = par (s0 1).2.2)
    (hE : ∀ E : Matrix (Fin 4) (Fin 4) ℂ, APFTarget.PosContraction E → ∀ ε : ℝ, 0 < ε →
      ∃ x : (jointFragment sem oneWorldMeets s0).Ef,
        APFTarget.Near ε (Matrix.of fun k l => jointEffOp x.1 x.2 (corners.symm k) (corners.symm l)) E)
    (hM : ∀ (k : ℕ) (Es : Fin k → Matrix (Fin 4) (Fin 4) ℂ), (∀ i, APFTarget.PosContraction (Es i)) →
      (∑ i, Es i) = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ (m : (jointFragment sem oneWorldMeets s0).Ms) (σ : (jointFragment sem oneWorldMeets s0).Out m ≃ Fin k),
        ∀ o, APFTarget.Near ε (Matrix.of fun k' l =>
          jointEffOp ((jointFragment sem oneWorldMeets s0).effectOf m o).1
            ((jointFragment sem oneWorldMeets s0).effectOf m o).2 (corners.symm k') (corners.symm l)) (Es (σ o))) :
    APFTarget.StrongTargetAsRuled (jointFragment sem oneWorldMeets s0) (jointProcs sem oneWorldMeets s0) := by
  have hG := APFOne.FrameThm.world_hG sem h0 h1 h2 h3
  obtain ⟨hl, hr, hcz⟩ := the_one_worlds_gate_trees sem h0 h1 h2
  refine ⟨{ n := 4
            ρ := rhoJ
            e := fun x => Matrix.of fun k l => jointEffOp x.1 x.2 (corners.symm k) (corners.symm l)
            effects_pos := APFSib.JointFragThm.joint_effects_pos sem oneWorldMeets s0
            states_density := jstates_density
            meas_sum := fun m => APFSib.JointFragThm.joint_meas_sum sem oneWorldMeets s0 m
            weight_trace := fun σ x => APFSib.JointFragThm.joint_weight_trace sem oneWorldMeets s0 σ x },
    ?_, ⟨hE, ?_, hM⟩, ?_⟩
  · intro t
    refine ⟨leafNM t * 4, fun q => (APFSib.ResJoint.carrierKF t q).submatrix corners.symm corners.symm, ?_,
      fun σ => ?_⟩
    · simp only [APFSib.MeetWorldThm.ct_eq4]
      exact APFSib.ResJointThm.carrierKF_sum_one_corners sem oneWorldMeets t
    · simp only [APFSib.MeetWorldThm.ct_eq4]
      exact APFSib.ResJointThm.rhoJ_kmixAct (APFSib.ResJoint.carrierKF t)
        (APFSib.ResJointThm.carrierKF_sum_one sem oneWorldMeets t) σ
        (fun v hv q => APFSib.MeetWorldThm.shares_of_gform4 _
          (APFSib.ResJointThm.gf_carrierKF sem oneWorldMeets hG t q) v hv)
  · exact fun ρ hρ ε hε =>
      APFSib.JointStates.every_density_of_rank_four_is_approached_by_the_matrix_of_a_mixture_of_joints ρ hρ ε hε
  · intro Q hQ ε hε
    exact APFOne.JointUnitaryThm.rhoJ_near_unitary sem oneWorldMeets hG _ hl hr hcz Q hQ ε hε s0 hs0

end Read

section Held

/-- **The held world's joint fragment on its named representation.** As the last theorem, for the world whose
meetings are held or read, on the representation Sib's row 213 builds (jointEffOpH read on the corners). -/
theorem the_held_worlds_joint_fragment_meets_the_far_end_as_ruled_given_its_effect_and_measurement_clauses
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (s0 : Fin 4 → Sit) (hs0 : par (s0 0).2.2 = par (s0 1).2.2)
    (hE : ∀ E : Matrix (Fin 4) (Fin 4) ℂ, APFTarget.PosContraction E → ∀ ε : ℝ, 0 < ε →
      ∃ x : (jointFragmentH sem oneWorldMeets s0).Ef,
        APFTarget.Near ε (Matrix.of fun k l => jointEffOpH x.1 x.2 (corners.symm k) (corners.symm l)) E)
    (hM : ∀ (k : ℕ) (Es : Fin k → Matrix (Fin 4) (Fin 4) ℂ), (∀ i, APFTarget.PosContraction (Es i)) →
      (∑ i, Es i) = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ (m : (jointFragmentH sem oneWorldMeets s0).Ms) (σ : (jointFragmentH sem oneWorldMeets s0).Out m ≃ Fin k),
        ∀ o, APFTarget.Near ε (Matrix.of fun k' l =>
          jointEffOpH ((jointFragmentH sem oneWorldMeets s0).effectOf m o).1
            ((jointFragmentH sem oneWorldMeets s0).effectOf m o).2 (corners.symm k') (corners.symm l)) (Es (σ o))) :
    APFTarget.StrongTargetAsRuled (jointFragmentH sem oneWorldMeets s0) (jointProcsH sem oneWorldMeets s0) := by
  have hG := APFOne.FrameThm.world_hG sem h0 h1 h2 h3
  obtain ⟨hl, hr, hcz⟩ := the_one_worlds_gate_trees sem h0 h1 h2
  refine ⟨{ n := 4
            ρ := rhoJ
            e := fun x => Matrix.of fun k l => jointEffOpH x.1 x.2 (corners.symm k) (corners.symm l)
            effects_pos := jointH_effects_pos sem oneWorldMeets s0
            states_density := jstates_density
            meas_sum := fun m => jointH_meas_sum sem oneWorldMeets s0 m
            weight_trace := fun σ x => jointH_weight_trace sem oneWorldMeets s0 σ x },
    ?_, ⟨hE, ?_, hM⟩, ?_⟩
  · intro t
    refine ⟨leafNM t * 4, fun q => (carrierKH t q).submatrix corners.symm corners.symm, ?_, fun σ => ?_⟩
    · simp only [APFSib.MeetWorldThm.ct_eq4]
      exact carrierKH_sum_one_corners sem oneWorldMeets t
    · simp only [APFSib.MeetWorldThm.ct_eq4]
      exact APFSib.ResJointThm.rhoJ_kmixAct (carrierKH t) (carrierKH_sum_one sem oneWorldMeets t) σ
        (fun v hv q => APFSib.MeetWorldThm.shares_of_gform4 _ (gf_carrierKH sem oneWorldMeets hG t q) v hv)
  · exact fun ρ hρ ε hε =>
      APFSib.JointStates.every_density_of_rank_four_is_approached_by_the_matrix_of_a_mixture_of_joints ρ hρ ε hε
  · intro Q hQ ε hε
    exact APFSib.HeldOfThm.rhoJ_near_unitary_of_the_held_world sem oneWorldMeets hG _
      (fun V hV δ hδ s hs => APFSib.HeldOfThm.a_gate_tree_of_the_read_world_is_one_of_the_held_world _ δ _
        (hl V hV δ hδ s hs))
      (fun V hV δ hδ s hs => APFSib.HeldOfThm.a_gate_tree_of_the_read_world_is_one_of_the_held_world _ δ _
        (hr V hV δ hδ s hs))
      (fun δ hδ s hs => APFSib.HeldOfThm.a_gate_tree_of_the_read_world_is_one_of_the_held_world _ δ _
        (hcz δ hδ s hs))
      Q hQ ε hε s0 hs0

end Held

end APFOne.JointFarEnd
