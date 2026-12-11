/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_a_score_on_joints_that_meets_the_parallelogram_law_and_scores_tallies_as_a_pair_sum_is_half_of_c_times_the_joints_weight_and_its_tables_shares_are_the_worlds_weights
title: A score on joints that meets the parallelogram law and scores tallies as a pair sum is half of c times
 the joint's weight, and its table's shares are the world's weights
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 19:23 Pacific: "proceed - continue to coordiante with builder". The builder's row
 271 (pass 335, APFOne.ParallelogramThm: on_a_joint_the_parallelogram_law_gives_the_hinges_form_with_a_symmetric_table).
 This seat's row 272 (APFSib.JointTallyThm). Definitions: APFSib.JointWays, APFSib.UnitWays, APFSib.ScoreShare,
 the hinge of 2026-11-27 (APFSib.Score).
status: PROVED, from the files named. It joins the builder's row 271 to this seat's row 272. Its hypotheses are
 two: the parallelogram law for a score on joints, on the joint's eight whole-number coordinates; and that the
 score of the number of every tally is a table on pairs of unit ways summed over the tally's pairs. Neither is
 derived.
statement: in words. Take a score on joints. Let it meet the parallelogram law on the eight whole-number
 coordinates. Let it score the number of every tally of unit ways on a joint as a table on pairs of unit ways
 summed over the tally's pairs, where that table is nought between corners, is kept by a knock of both ways, is
 turned over by crossing the second way, and is c on the first reading of each corner with itself.
 1. (a_table_c_over_two_on_the_diagonal_has_its_two_entries_adding_so) A helper on tables.
 2. Then the score is the hinge's form of a symmetric table, and that table is c / 2 on the diagonal and nought
    off it.
 3. So on every joint the score is c / 2 times the joint's weight.
 4. With c not nought, the shares that table gives every effect of the joint on every mixture are the world's
    weights, with meetings read and with meetings held or read.
 5. And for the one world, at every s0 whose carriers share a parity, the far end as ruled gives those shares
    by the trace rule.
note: What it shows. With the law and the pair sum, none of the hinge's four conditions on the whole span is
 asked: not symmetry, not the common quarter turn, not corners apart, not corner units. They are replaced by
 the law on whole numbers and four conditions on the readings at one corner. What it does not show. The law.
 That a joint holds a tally. And the score here is said of joints, whose parts are whole; the shares are those
 of its table on what the instruments leave, which is off the whole numbers. That the score there is that
 table's is given, not derived. Nothing here says a score or a share is a probability. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_a_score_that_meets_the_parallelogram_law_is_the_form_of_one_symmetric_table_on_whole_number_coordinates_so_on_a_joint_it_is_the_hinges_form
import Theorems.Thm_APFSib_a_tally_of_unit_ways_on_a_joint_scored_over_pairs_gives_the_joints_weight_and_a_table_that_scores_tallies_so_gives_the_share_the_far_ends_trace_rule_is_proved_of

set_option autoImplicit false

namespace APFSib.LawAndTallyThm

section Tables

open APFSib.Score APFSib.ScoreShare APFSib.UnitWays APFSib.JointWays

theorem a_table_c_over_two_on_the_diagonal_has_its_two_entries_adding_so (G : Fin 8 → Fin 8 → ℝ) (c : ℝ)
    (hD : ∀ i j, G i j = if i = j then c / 2 else 0) (i j : Fin 8) :
    G i j + G j i = if i = j then 2 * (c / 2) else 0 := by
  rw [hD i j, hD j i]
  by_cases h : i = j
  · rw [if_pos h, if_pos h.symm, if_pos h]
    ring
  · rw [if_neg h, if_neg (fun (e : j = i) => h e.symm), if_neg h]
    ring

/-- **A score on joints that meets the parallelogram law and scores tallies as a pair sum is the hinge's form
of the table that is c / 2 on the diagonal and nought off it.** -/
theorem a_score_on_joints_that_meets_the_parallelogram_law_and_scores_tallies_as_a_pair_sum_is_the_form_of_the_table_c_over_two_on_the_diagonal
    (s : APFPaper6.TwoWays.Joint2 → ℝ)
    (hP : ∀ a b : Fin 8 → ℤ,
      s (ofCoords8 (a + b)) + s (ofCoords8 (a - b)) = 2 * s (ofCoords8 a) + 2 * s (ofCoords8 b))
    (g : JWay → JWay → ℝ) (c : ℝ)
    (hz : ∀ v v' : JWay, (v.1 ≠ v'.1 ∨ v.2.1 ≠ v'.2.1) → g v v' = 0)
    (hk : ∀ v v' : JWay, g (v.1, knockU v.2) (v'.1, knockU v'.2) = g v v')
    (ho : ∀ v v' : JWay, g v (v'.1, oppU v'.2) = -g v v')
    (hc : ∀ b h, g (b, h, false, false) (b, h, false, false) = c)
    (hT : ∀ n : JTally, s (numJ n) = pairJ g n n) :
    ∃ G : Fin 8 → Fin 8 → ℝ, Symm8 G ∧ (∀ J, s J = form8 G J J) ∧
      ∀ i j, G i j = if i = j then c / 2 else 0 := by
  obtain ⟨G, hS, hG⟩ :=
    APFOne.ParallelogramThm.on_a_joint_the_parallelogram_law_gives_the_hinges_form_with_a_symmetric_table s hP
  have hQ := APFSib.JointTallyThm.a_table_that_scores_tallies_as_the_pair_sum_has_its_two_entries_adding_to_c_on_the_diagonal_and_nought_off_it
    G g c hz hk ho hc (fun n => (hG (numJ n)).symm.trans (hT n))
  refine ⟨G, hS, hG, fun i j => ?_⟩
  have h := hQ i j
  rw [← hS i j] at h
  by_cases hij : i = j
  · rw [if_pos hij] at h ⊢
    linarith
  · rw [if_neg hij] at h ⊢
    linarith

/-- **So on every joint the score is c / 2 times the joint's weight.** -/
theorem a_score_on_joints_that_meets_the_parallelogram_law_and_scores_tallies_as_a_pair_sum_is_half_of_c_times_the_joints_weight
    (s : APFPaper6.TwoWays.Joint2 → ℝ)
    (hP : ∀ a b : Fin 8 → ℤ,
      s (ofCoords8 (a + b)) + s (ofCoords8 (a - b)) = 2 * s (ofCoords8 a) + 2 * s (ofCoords8 b))
    (g : JWay → JWay → ℝ) (c : ℝ)
    (hz : ∀ v v' : JWay, (v.1 ≠ v'.1 ∨ v.2.1 ≠ v'.2.1) → g v v' = 0)
    (hk : ∀ v v' : JWay, g (v.1, knockU v.2) (v'.1, knockU v'.2) = g v v')
    (ho : ∀ v v' : JWay, g v (v'.1, oppU v'.2) = -g v v')
    (hc : ∀ b h, g (b, h, false, false) (b, h, false, false) = c)
    (hT : ∀ n : JTally, s (numJ n) = pairJ g n n) (J : APFPaper6.TwoWays.Joint2) :
    s J = c / 2 * (APFPaper6.TwoWays.jweight J : ℝ) := by
  obtain ⟨G, _, hG, hD⟩ :=
    a_score_on_joints_that_meets_the_parallelogram_law_and_scores_tallies_as_a_pair_sum_is_the_form_of_the_table_c_over_two_on_the_diagonal
      s hP g c hz hk ho hc hT
  rw [hG J, APFSib.JointTallyThm.such_a_table_scores_a_joint_with_itself_k_times_its_weight G (c / 2)
    (a_table_c_over_two_on_the_diagonal_has_its_two_entries_adding_so G c hD) J]

end Tables

section Shares

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.JointBridge APFSib.HoldWorld APFSib.JointFrag
  APFSib.JointFragH APFSib.Score APFSib.ScoreShare APFSib.UnitWays APFSib.JointWays

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {s0 : Fin 4 → S}

/-- **With c not nought, the shares its table gives are the world's weights, with meetings read and with
meetings held or read.** -/
theorem the_shares_of_the_table_of_a_score_that_meets_the_parallelogram_law_and_scores_tallies_as_a_pair_sum_are_the_worlds_weights
    (s : APFPaper6.TwoWays.Joint2 → ℝ)
    (hP : ∀ a b : Fin 8 → ℤ,
      s (ofCoords8 (a + b)) + s (ofCoords8 (a - b)) = 2 * s (ofCoords8 a) + 2 * s (ofCoords8 b))
    (g : JWay → JWay → ℝ) (c : ℝ)
    (hz : ∀ v v' : JWay, (v.1 ≠ v'.1 ∨ v.2.1 ≠ v'.2.1) → g v v' = 0)
    (hk : ∀ v v' : JWay, g (v.1, knockU v.2) (v'.1, knockU v'.2) = g v v')
    (ho : ∀ v v' : JWay, g v (v'.1, oppU v'.2) = -g v v')
    (hc : ∀ b h, g (b, h, false, false) (b, h, false, false) = c)
    (hT : ∀ n : JTally, s (numJ n) = pairJ g n n) (hc0 : c ≠ 0) :
    ∃ G : Fin 8 → Fin 8 → ℝ, Symm8 G ∧ (∀ J, s J = form8 G J J) ∧
      (∀ (σ : JMix) (x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool)),
        scoreShare G σ x = APFSib.JointFrag.jointWeight σ x) ∧
      (∀ (σ : JMix) (x : Σ t : TreeM (JAct4H A meets) (jsem4H sem meets) s0, (Fin (leafNM t) → Bool)),
        scoreShareH G σ x = jointWeightH σ x) := by
  obtain ⟨G, hS, hG, hD⟩ :=
    a_score_on_joints_that_meets_the_parallelogram_law_and_scores_tallies_as_a_pair_sum_is_the_form_of_the_table_c_over_two_on_the_diagonal
      s hP g c hz hk ho hc hT
  exact ⟨G, hS, hG,
    fun σ x => APFSib.JointTallyThm.with_meetings_read_the_share_of_a_table_whose_two_entries_add_so_is_the_worlds_weight
      G (c / 2) (a_table_c_over_two_on_the_diagonal_has_its_two_entries_adding_so G c hD)
      (div_ne_zero hc0 two_ne_zero) σ x,
    fun σ x => APFSib.JointTallyThm.with_meetings_held_or_read_the_share_of_a_table_whose_two_entries_add_so_is_the_worlds_weight
      G (c / 2) (a_table_c_over_two_on_the_diagonal_has_its_two_entries_adding_so G c hD)
      (div_ne_zero hc0 two_ne_zero) σ x⟩

end Shares

section TheOneWorld

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.JointBridge APFSib.HoldWorld APFSib.JointFrag
  APFSib.JointFragH APFSib.Score APFSib.ScoreShare APFSib.UnitWays APFSib.JointWays
open APFOne.Parity APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
  APFSib.ResRetry APFSib.PrepProg APFSib.CZResource

/-- **For the one world, the far end as ruled gives, by the trace rule, the shares of the table of every score
on joints that meets the parallelogram law and scores tallies as a pair sum.** -/
theorem for_the_one_world_where_the_carriers_share_a_parity_the_far_end_as_ruled_gives_the_shares_of_the_table_of_every_score_that_meets_the_law_and_scores_tallies_as_a_pair_sum
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (s0 : Fin 4 → Sit) (hs0 : par (s0 0).2.2 = par (s0 1).2.2)
    (s : APFPaper6.TwoWays.Joint2 → ℝ)
    (hP : ∀ a b : Fin 8 → ℤ,
      s (ofCoords8 (a + b)) + s (ofCoords8 (a - b)) = 2 * s (ofCoords8 a) + 2 * s (ofCoords8 b))
    (g : JWay → JWay → ℝ) (c : ℝ)
    (hz : ∀ v v' : JWay, (v.1 ≠ v'.1 ∨ v.2.1 ≠ v'.2.1) → g v v' = 0)
    (hk : ∀ v v' : JWay, g (v.1, knockU v.2) (v'.1, knockU v'.2) = g v v')
    (ho : ∀ v v' : JWay, g v (v'.1, oppU v'.2) = -g v v')
    (hc : ∀ b h, g (b, h, false, false) (b, h, false, false) = c)
    (hT : ∀ n : JTally, s (numJ n) = pairJ g n n) (hc0 : c ≠ 0) :
    ∃ G : Fin 8 → Fin 8 → ℝ, Symm8 G ∧ (∀ J, s J = form8 G J J) ∧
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
  obtain ⟨G, hS, hG, hD⟩ :=
    a_score_on_joints_that_meets_the_parallelogram_law_and_scores_tallies_as_a_pair_sum_is_the_form_of_the_table_c_over_two_on_the_diagonal
      s hP g c hz hk ho hc hT
  obtain ⟨hR, hH⟩ :=
    APFSib.JointTallyThm.for_the_one_world_where_the_carriers_share_a_parity_the_far_end_as_ruled_gives_the_shares_of_every_table_whose_two_entries_add_so
      sem h0 h1 h2 h3 s0 hs0 G (c / 2) (a_table_c_over_two_on_the_diagonal_has_its_two_entries_adding_so G c hD)
      (div_ne_zero hc0 two_ne_zero)
  exact ⟨G, hS, hG, hR, hH⟩

end TheOneWorld

end APFSib.LawAndTallyThm
