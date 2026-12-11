/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_a_score_on_a_joint_that_meets_the_hinges_conditions_gives_every_effect_of_the_joint_the_share_that_the_far_ends_trace_rule_is_proved_of_with_meetings_read_and_held
title: A score on a joint that meets the hinge's conditions gives every effect of the joint the share that the
 far end's trace rule is proved of, with meetings read and with meetings held or read
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 16:13 Pacific: "proceed", to this seat's line "Next I type L6's clean closing
 theorem and try L7's row." L7 of this seat's page MISSING_LINKS, version 1. This seat's hinge of 2026-11-27
 (a_score_on_a_joint_with_the_product_rule_is_forced, on_a_joint_with_itself_the_forced_score_is_c_times_its_weight,
 form8_single, coords8_ofCoords8). The far end's sound representation (APFTarget.SoundRep, weight_trace). This
 seat's clean closing theorem of today. Definitions: APFSib.ScoreShare (parts8, scoreC, scoreShare, scoreShareH).
status: PROVED, from named conditions on a table G that are not derived: it is symmetric, the common quarter
 turn keeps it, it is nought between joints wholly at two different corners, and it is c at each corner's unit.
 From item 5 on, c is not nought. Items 1 to 6 are about supplied data and any sem. Item 7 is for the one world.
statement: in words.
 1. (parts8_toC, the first two) The eight real parts of a joint's four complex numbers are its eight
    coordinates. So on two joints the carried score is the hinge's form.
 2. (the third) A table that meets the hinge's four conditions is c on the diagonal and nought off it.
 3. (the fourth) So the carried score of two fours of complex numbers is c times the sum of the products of
    their eight real parts.
 4. (the fifth) So of four complex numbers with themselves it is c times their squared size.
 5. (the sixth and seventh) So, for c not nought, the share such a table gives an effect of the joint on a
    mixture of joints is the world's weight of that effect on that mixture: with meetings read, jointWeight;
    with meetings held or read, jointWeightH.
 6. (the eighth and ninth) So every sound representation R of either joint fragment gives that share by the
    trace rule: the share is the real part of the trace of R's state times R's effect.
 7. (the last) For every sem whose four instruments are the one world's, at every s0 whose carriers share a
    parity, each joint fragment has a sound representation with ProcessRep, KSaturationClosure and
    KProcessUnitary, which is StrongTargetAsRuled written out, and which gives every such table's shares by the
    trace rule.
note: What it joins. The hinge says a score on a joint that meets its conditions is c times the weight. The
 far end's trace rule is proved of the world's weight. Here the two are one statement. What stays a
 hypothesis: all four conditions on G. The third is the product rule for two ways, which the hinge's own file
 says is K4's composition and not K1's. That a score is carried over a joint as a table at all is the carrying
 the hinge assumes. Its reading on parts that are not whole is the definition file's choice. With c nought the
 table is nought and gives no shares. Not said: that a share or a weight is a probability; anything of the
 inputs; anything of a world but the one world in item 7. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFSib_AScoreCarriedFromAJointToFourComplexNumbersByItsTableOnTheirEightRealPartsAndTheShareItGivesAnEffectOfTheJointOnAMixture
import Theorems.Thm_APFSib_K1s_score_carried_over_a_ways_number_is_forced_to_be_the_weight_and_adds_over_a_tests_outcomes_while_on_a_joint_K1_adds_where_the_weight_multiplies
import Theorems.Thm_APFSib_the_closing_theorem_on_rank_four_called_from_the_two_clauses_the_joints_representation_and_the_instruments_alone_with_no_call_of_the_theorem_of_record

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.JointBridge APFSib.HoldWorld APFSib.JointFrag
  APFSib.JointFragH APFSib.Score APFSib.ScoreShare

namespace APFSib.ScoreShareThm

section Tables

/-- **The eight real parts of a joint's four complex numbers are its eight coordinates.** -/
theorem parts8_toC (J : APFPaper6.TwoWays.Joint2) : parts8 (APFSib.Place.toC J) = coords8 J := by
  funext i
  fin_cases i <;> rfl

/-- **On two joints the carried score is the hinge's form.** -/
theorem on_two_joints_the_carried_score_is_the_hinges_form (G : Fin 8 → Fin 8 → ℝ)
    (J J' : APFPaper6.TwoWays.Joint2) :
    scoreC G (APFSib.Place.toC J) (APFSib.Place.toC J') = form8 G J J' := by
  unfold scoreC form8
  rw [parts8_toC, parts8_toC]

/-- **A table that meets the hinge's conditions is `c` on the diagonal and nought off it.** -/
theorem a_table_that_meets_the_hinges_conditions_is_c_on_the_diagonal_and_nought_off_it
    (G : Fin 8 → Fin 8 → ℝ) (c : ℝ) (hS : Symm8 G) (hJ : KeptByTheCommonQuarterTurn8 G)
    (hA : CornersApart8 G) (hC : CornerUnits8 G c) (i j : Fin 8) :
    G i j = if i = j then c else 0 := by
  have h := a_score_on_a_joint_with_the_product_rule_is_forced G c hS hJ hA hC
    (ofCoords8 (Pi.single i 1)) (ofCoords8 (Pi.single j 1))
  rw [form8_single] at h
  rw [h]
  have hco : ∀ (v : Fin 8 → ℤ) (k : Fin 8), coords8 (ofCoords8 v) k = (v k : ℝ) := fun v k => by
    rw [coords8_ofCoords8]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Finset.sum_eq_single i]
    · rw [hco, Pi.single_eq_same, Int.cast_one, mul_one, mul_one]
    · intro k _ hk
      rw [hco, Pi.single_eq_of_ne hk, Int.cast_zero, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [if_neg hij, Finset.sum_eq_zero, mul_zero]
    intro k _
    by_cases hk : k = i
    · subst hk
      rw [hco _ k, hco _ k, Pi.single_eq_of_ne hij, Int.cast_zero, mul_zero]
    · rw [hco, Pi.single_eq_of_ne hk, Int.cast_zero, zero_mul]

/-- **The carried score of a table that meets the hinge's conditions is forced.** -/
theorem the_carried_score_of_a_table_that_meets_the_hinges_conditions_is_forced
    (G : Fin 8 → Fin 8 → ℝ) (c : ℝ) (hS : Symm8 G) (hJ : KeptByTheCommonQuarterTurn8 G)
    (hA : CornersApart8 G) (hC : CornerUnits8 G c) (u v : Fin 2 × Fin 2 → ℂ) :
    scoreC G u v = c * ∑ i, parts8 u i * parts8 v i := by
  unfold scoreC APFPaper5.K1.tableForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [a_table_that_meets_the_hinges_conditions_is_c_on_the_diagonal_and_nought_off_it G c hS hJ hA hC i i,
      if_pos rfl]
    ring
  · intro j _ hj
    rw [a_table_that_meets_the_hinges_conditions_is_c_on_the_diagonal_and_nought_off_it G c hS hJ hA hC i j,
      if_neg (fun h => hj h.symm), mul_zero, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- **Of four complex numbers with themselves it is `c` times their squared size.** -/
theorem the_forced_score_of_four_complex_numbers_with_themselves_is_c_times_their_squared_size
    (G : Fin 8 → Fin 8 → ℝ) (c : ℝ) (hS : Symm8 G) (hJ : KeptByTheCommonQuarterTurn8 G)
    (hA : CornersApart8 G) (hC : CornerUnits8 G c) (u : Fin 2 × Fin 2 → ℂ) :
    scoreC G u u = c * ∑ a : Fin 2 × Fin 2, Complex.normSq (u a) := by
  rw [the_carried_score_of_a_table_that_meets_the_hinges_conditions_is_forced G c hS hJ hA hC]
  congr 1
  rw [Fin.sum_univ_eight, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  show (u (0, 0)).re * (u (0, 0)).re + (u (0, 0)).im * (u (0, 0)).im + (u (0, 1)).re * (u (0, 1)).re +
      (u (0, 1)).im * (u (0, 1)).im + (u (1, 0)).re * (u (1, 0)).re + (u (1, 0)).im * (u (1, 0)).im +
      (u (1, 1)).re * (u (1, 1)).re + (u (1, 1)).im * (u (1, 1)).im = _
  ring

end Tables

section Shares

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {s0 : Fin 4 → S}

/-- **With meetings read, the share of a forced score is the world's weight.** -/
theorem with_meetings_read_the_share_a_forced_score_gives_is_the_worlds_weight
    (G : Fin 8 → Fin 8 → ℝ) (c : ℝ) (hS : Symm8 G) (hJ : KeptByTheCommonQuarterTurn8 G)
    (hA : CornersApart8 G) (hC : CornerUnits8 G c) (hc : c ≠ 0) (σ : JMix)
    (x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool)) :
    scoreShare G σ x = APFSib.JointFrag.jointWeight σ x := by
  unfold scoreShare APFSib.JointFrag.jointWeight
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [on_a_joint_with_itself_the_forced_score_is_c_times_its_weight G c hS hJ hA hC]
  have hnum : (∑ q : Fin (leafNM x.1) × (Fin 2 × Fin 2), if x.2 q.1 then
        scoreC G (carrierK4 x.1 q *ᵥ APFSib.Place.toC (σ.2.1 i).2)
          (carrierK4 x.1 q *ᵥ APFSib.Place.toC (σ.2.1 i).2) else 0) =
      c * ∑ q : Fin (leafNM x.1) × (Fin 2 × Fin 2), if x.2 q.1 then
        ∑ a, Complex.normSq ((carrierK4 x.1 q *ᵥ APFSib.Place.toC (σ.2.1 i).2) a) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : x.2 q.1 = true
    · rw [if_pos hq, if_pos hq]
      exact the_forced_score_of_four_complex_numbers_with_themselves_is_c_times_their_squared_size
        G c hS hJ hA hC _
    · rw [if_neg hq, if_neg hq, mul_zero]
  rw [hnum, mul_div_mul_left _ _ hc]
  rfl

/-- **With meetings held or read, the share of a forced score is the world's weight.** -/
theorem with_meetings_held_or_read_the_share_a_forced_score_gives_is_the_worlds_weight
    (G : Fin 8 → Fin 8 → ℝ) (c : ℝ) (hS : Symm8 G) (hJ : KeptByTheCommonQuarterTurn8 G)
    (hA : CornersApart8 G) (hC : CornerUnits8 G c) (hc : c ≠ 0) (σ : JMix)
    (x : Σ t : TreeM (JAct4H A meets) (jsem4H sem meets) s0, (Fin (leafNM t) → Bool)) :
    scoreShareH G σ x = jointWeightH σ x := by
  unfold scoreShareH jointWeightH
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [on_a_joint_with_itself_the_forced_score_is_c_times_its_weight G c hS hJ hA hC]
  have hnum : (∑ q : Fin (leafNM x.1) × (Fin 2 × Fin 2), if x.2 q.1 then
        scoreC G (carrierK4H x.1 q *ᵥ APFSib.Place.toC (σ.2.1 i).2)
          (carrierK4H x.1 q *ᵥ APFSib.Place.toC (σ.2.1 i).2) else 0) =
      c * ∑ q : Fin (leafNM x.1) × (Fin 2 × Fin 2), if x.2 q.1 then
        ∑ a, Complex.normSq ((carrierK4H x.1 q *ᵥ APFSib.Place.toC (σ.2.1 i).2) a) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : x.2 q.1 = true
    · rw [if_pos hq, if_pos hq]
      exact the_forced_score_of_four_complex_numbers_with_themselves_is_c_times_their_squared_size
        G c hS hJ hA hC _
    · rw [if_neg hq, if_neg hq, mul_zero]
  rw [hnum, mul_div_mul_left _ _ hc]
  rfl

/-- **Every sound representation of the joint fragment with meetings read gives a forced score's share by the
trace rule.** -/
theorem every_sound_representation_of_the_joint_fragment_gives_a_forced_scores_share_by_the_trace_rule
    (G : Fin 8 → Fin 8 → ℝ) (c : ℝ) (hS : Symm8 G) (hJ : KeptByTheCommonQuarterTurn8 G)
    (hA : CornersApart8 G) (hC : CornerUnits8 G c) (hc : c ≠ 0)
    (R : APFTarget.SoundRep (jointFragment sem meets s0)) (σ : JMix)
    (x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool)) :
    scoreShare G σ x = (APFTarget.tr (R.ρ σ * R.e x)).re := by
  rw [with_meetings_read_the_share_a_forced_score_gives_is_the_worlds_weight G c hS hJ hA hC hc σ x]
  exact R.weight_trace σ x

/-- **Every sound representation of the joint fragment with meetings held or read gives a forced score's share
by the trace rule.** -/
theorem every_sound_representation_of_the_held_worlds_joint_fragment_gives_a_forced_scores_share_by_the_trace_rule
    (G : Fin 8 → Fin 8 → ℝ) (c : ℝ) (hS : Symm8 G) (hJ : KeptByTheCommonQuarterTurn8 G)
    (hA : CornersApart8 G) (hC : CornerUnits8 G c) (hc : c ≠ 0)
    (R : APFTarget.SoundRep (jointFragmentH sem meets s0)) (σ : JMix)
    (x : Σ t : TreeM (JAct4H A meets) (jsem4H sem meets) s0, (Fin (leafNM t) → Bool)) :
    scoreShareH G σ x = (APFTarget.tr (R.ρ σ * R.e x)).re := by
  rw [with_meetings_held_or_read_the_share_a_forced_score_gives_is_the_worlds_weight G c hS hJ hA hC hc σ x]
  exact R.weight_trace σ x

end Shares

section TheOneWorld

open APFOne.Parity APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
  APFSib.ResRetry APFSib.PrepProg APFSib.CZResource

/-- **For the one world, the far end as ruled gives every forced score's shares by the trace rule.** For every
sem whose four instruments are the one world's, at every s0 whose carriers share a parity, and every table that
meets the hinge's conditions with `c` not nought: each joint fragment has a sound representation with
ProcessRep, KSaturationClosure and KProcessUnitary that gives the table's share of every effect on every mixture
as the real part of the trace of its state times its effect. -/
theorem for_the_one_world_where_the_carriers_share_a_parity_the_far_end_as_ruled_gives_every_forced_scores_shares_by_the_trace_rule
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (s0 : Fin 4 → Sit) (hs0 : par (s0 0).2.2 = par (s0 1).2.2)
    (G : Fin 8 → Fin 8 → ℝ) (c : ℝ) (hS : Symm8 G) (hJ : KeptByTheCommonQuarterTurn8 G)
    (hA : CornersApart8 G) (hC : CornerUnits8 G c) (hc : c ≠ 0) :
    (∃ R : APFTarget.SoundRep (jointFragment sem oneWorldMeets s0),
      APFTarget.ProcessRep R (jointProcs sem oneWorldMeets s0) ∧ APFTarget.KSaturationClosure R ∧
      APFTarget.KProcessUnitary R (jointProcs sem oneWorldMeets s0) ∧
      ∀ (σ : JMix) (x : Σ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s0,
          (Fin (leafNM t) → Bool)),
        scoreShare G σ x = (APFTarget.tr (R.ρ σ * R.e x)).re) ∧
    (∃ R : APFTarget.SoundRep (jointFragmentH sem oneWorldMeets s0),
      APFTarget.ProcessRep R (jointProcsH sem oneWorldMeets s0) ∧ APFTarget.KSaturationClosure R ∧
      APFTarget.KProcessUnitary R (jointProcsH sem oneWorldMeets s0) ∧
      ∀ (σ : JMix) (x : Σ t : TreeM (JAct4H (fun _ => Fin 4) oneWorldMeets) (jsem4H sem oneWorldMeets) s0,
          (Fin (leafNM t) → Bool)),
        scoreShareH G σ x = (APFTarget.tr (R.ρ σ * R.e x)).re) := by
  obtain ⟨⟨R, hP, hK, hV⟩, ⟨RH, hPH, hKH, hVH⟩⟩ :=
    APFSib.CleanClosingThm.for_the_one_world_where_the_carriers_share_a_parity_the_joint_meets_the_far_end_as_ruled_on_rank_four_from_the_joints_representation
      sem h0 h1 h2 h3 s0 hs0
  exact ⟨⟨R, hP, hK, hV, fun σ x =>
      every_sound_representation_of_the_joint_fragment_gives_a_forced_scores_share_by_the_trace_rule
        G c hS hJ hA hC hc R σ x⟩,
    ⟨RH, hPH, hKH, hVH, fun σ x =>
      every_sound_representation_of_the_held_worlds_joint_fragment_gives_a_forced_scores_share_by_the_trace_rule
        G c hS hJ hA hC hc RH σ x⟩⟩

end TheOneWorld

end APFSib.ScoreShareThm
