/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_a_symmetric_score_on_a_joint_that_the_common_quarter_turn_keeps_and_that_agrees_with_K1_on_pairs_read_together_gives_the_share_the_far_ends_trace_rule_is_proved_of
title: A symmetric score on a joint that the common quarter turn keeps and that agrees with K1 on pairs read
 together gives every effect of the joint the share that the far end's trace rule is proved of
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 16:32 Pacific: "proceed", to this seat's line on L1 as a table of conditions.
 Found in making that table: this seat's row 28 of 2026-11-27 (k1_on_pairs_holds_the_corners_apart), on the
 author's call 34 of 2026-11-27 09:08 Pacific ("yes, proeed as advised": for a family read together, its record
 is the pair of its members' records), already gives two of row 267's four conditions. This seat's row 267 of
 today. Definitions: APFSib.Score.K1OnPairs8 (2026-11-27), APFSib.ScoreShare (today).
status: PROVED, from three named conditions on a table G and a number eps that are not derived: G is symmetric,
 the common quarter turn keeps it, and it agrees with K1's ruled score on pairs read together at cost eps. And
 eps is not nought. Items 1 and 2 are about supplied data and any sem. Item 3 is for the one world.
statement: in words.
 1. (the first two) For such a table and eps not nought, the share the table gives an effect of the joint on a
    mixture of joints is the world's weight: with meetings read, jointWeight; with meetings held or read,
    jointWeightH.
 2. (the next two) So every sound representation R of either joint fragment gives that share as the real part
    of the trace of R's state times R's effect.
 3. (the last) For every sem whose four instruments are the one world's, at every s0 whose carriers share a
    parity, and every such table: each joint fragment has a sound representation with ProcessRep,
    KSaturationClosure and KProcessUnitary that gives the table's share of every effect on every mixture by the
    trace rule.
note: What it changes. Row 267 asks that the table be nought between joints wholly at two different corners
 and be c at each corner's unit. Row 28 proves both, with c twice eps, of a table that agrees with K1's ruled
 score on pairs read together. So here the product rule is not a separate condition: it is what the ruled
 reading of call 34 gives. What stays a hypothesis: that a score is carried over a joint as a symmetric table;
 that the common quarter turn keeps it; and the agreement with K1 on pairs, which rests on the author's ruling
 and not on an input. That eps is not nought is in B06's words, where epsilon is positive. The reading on parts
 that are not whole is row 267's definition. Not said: that a share or a weight is a probability; anything of
 the inputs; anything of families of three or more read together. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_score_on_a_joint_that_meets_the_hinges_conditions_gives_every_effect_of_the_joint_the_share_that_the_far_ends_trace_rule_is_proved_of_with_meetings_read_and_held
import Theorems.Thm_APFSib_read_together_a_joints_record_is_the_pair_so_K1s_ruled_score_holds_the_corners_apart_forces_the_weight_makes_every_making_an_effect_and_is_faithful

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.JointBridge APFSib.HoldWorld APFSib.JointFrag
  APFSib.JointFragH APFSib.Score APFSib.ScoreShare

namespace APFSib.ScoreShareK1Thm

section Shares

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {s0 : Fin 4 → S}

/-- **With meetings read, the share of a score that agrees with K1 on pairs is the world's weight.** -/
theorem with_meetings_read_the_share_of_a_score_that_agrees_with_k1_on_pairs_is_the_worlds_weight
    (G : Fin 8 → Fin 8 → ℝ) (eps : ℝ) (hS : Symm8 G) (hJ : KeptByTheCommonQuarterTurn8 G)
    (hK : K1OnPairs8 G eps) (heps : eps ≠ 0) (σ : JMix)
    (x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool)) :
    scoreShare G σ x = APFSib.JointFrag.jointWeight σ x := by
  obtain ⟨hA, hC⟩ := k1_on_pairs_holds_the_corners_apart G eps hK
  exact APFSib.ScoreShareThm.with_meetings_read_the_share_a_forced_score_gives_is_the_worlds_weight
    G (2 * eps) hS hJ hA hC (mul_ne_zero two_ne_zero heps) σ x

/-- **With meetings held or read, the share of a score that agrees with K1 on pairs is the world's weight.** -/
theorem with_meetings_held_or_read_the_share_of_a_score_that_agrees_with_k1_on_pairs_is_the_worlds_weight
    (G : Fin 8 → Fin 8 → ℝ) (eps : ℝ) (hS : Symm8 G) (hJ : KeptByTheCommonQuarterTurn8 G)
    (hK : K1OnPairs8 G eps) (heps : eps ≠ 0) (σ : JMix)
    (x : Σ t : TreeM (JAct4H A meets) (jsem4H sem meets) s0, (Fin (leafNM t) → Bool)) :
    scoreShareH G σ x = jointWeightH σ x := by
  obtain ⟨hA, hC⟩ := k1_on_pairs_holds_the_corners_apart G eps hK
  exact APFSib.ScoreShareThm.with_meetings_held_or_read_the_share_a_forced_score_gives_is_the_worlds_weight
    G (2 * eps) hS hJ hA hC (mul_ne_zero two_ne_zero heps) σ x

/-- **Every sound representation of the joint fragment with meetings read gives that share by the trace
rule.** -/
theorem every_sound_representation_of_the_joint_fragment_gives_the_share_of_a_score_that_agrees_with_k1_on_pairs
    (G : Fin 8 → Fin 8 → ℝ) (eps : ℝ) (hS : Symm8 G) (hJ : KeptByTheCommonQuarterTurn8 G)
    (hK : K1OnPairs8 G eps) (heps : eps ≠ 0)
    (R : APFTarget.SoundRep (jointFragment sem meets s0)) (σ : JMix)
    (x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool)) :
    scoreShare G σ x = (APFTarget.tr (R.ρ σ * R.e x)).re := by
  obtain ⟨hA, hC⟩ := k1_on_pairs_holds_the_corners_apart G eps hK
  exact APFSib.ScoreShareThm.every_sound_representation_of_the_joint_fragment_gives_a_forced_scores_share_by_the_trace_rule
    G (2 * eps) hS hJ hA hC (mul_ne_zero two_ne_zero heps) R σ x

/-- **Every sound representation of the joint fragment with meetings held or read gives that share by the
trace rule.** -/
theorem every_sound_representation_of_the_held_worlds_joint_fragment_gives_the_share_of_a_score_that_agrees_with_k1_on_pairs
    (G : Fin 8 → Fin 8 → ℝ) (eps : ℝ) (hS : Symm8 G) (hJ : KeptByTheCommonQuarterTurn8 G)
    (hK : K1OnPairs8 G eps) (heps : eps ≠ 0)
    (R : APFTarget.SoundRep (jointFragmentH sem meets s0)) (σ : JMix)
    (x : Σ t : TreeM (JAct4H A meets) (jsem4H sem meets) s0, (Fin (leafNM t) → Bool)) :
    scoreShareH G σ x = (APFTarget.tr (R.ρ σ * R.e x)).re := by
  obtain ⟨hA, hC⟩ := k1_on_pairs_holds_the_corners_apart G eps hK
  exact APFSib.ScoreShareThm.every_sound_representation_of_the_held_worlds_joint_fragment_gives_a_forced_scores_share_by_the_trace_rule
    G (2 * eps) hS hJ hA hC (mul_ne_zero two_ne_zero heps) R σ x

end Shares

section TheOneWorld

open APFOne.Parity APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
  APFSib.ResRetry APFSib.PrepProg APFSib.CZResource

/-- **For the one world, the far end as ruled gives the shares of every score that agrees with K1 on pairs
read together.** For every sem whose four instruments are the one world's, at every s0 whose carriers share a
parity, and every symmetric table that the common quarter turn keeps and that agrees with K1's ruled score on
pairs read together at a cost that is not nought: each joint fragment has a sound representation with
ProcessRep, KSaturationClosure and KProcessUnitary that gives the table's share of every effect on every mixture
as the real part of the trace of its state times its effect. -/
theorem for_the_one_world_where_the_carriers_share_a_parity_the_far_end_as_ruled_gives_the_shares_of_every_score_that_agrees_with_k1_on_pairs
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (s0 : Fin 4 → Sit) (hs0 : par (s0 0).2.2 = par (s0 1).2.2)
    (G : Fin 8 → Fin 8 → ℝ) (eps : ℝ) (hS : Symm8 G) (hJ : KeptByTheCommonQuarterTurn8 G)
    (hK : K1OnPairs8 G eps) (heps : eps ≠ 0) :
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
  obtain ⟨hA, hC⟩ := k1_on_pairs_holds_the_corners_apart G eps hK
  exact APFSib.ScoreShareThm.for_the_one_world_where_the_carriers_share_a_parity_the_far_end_as_ruled_gives_every_forced_scores_shares_by_the_trace_rule
    sem h0 h1 h2 h3 s0 hs0 G (2 * eps) hS hJ hA hC (mul_ne_zero two_ne_zero heps)

end TheOneWorld

end APFSib.ScoreShareK1Thm
