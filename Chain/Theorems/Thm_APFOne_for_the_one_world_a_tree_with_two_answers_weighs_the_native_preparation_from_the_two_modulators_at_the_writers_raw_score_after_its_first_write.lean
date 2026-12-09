/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 342, 2026-12-02; not gated, not reviewed)
name: APFOne_for_the_one_world_a_tree_with_two_answers_weighs_the_native_preparation_from_the_two_modulators_at_the_writers_raw_score_after_its_first_write
title: For the one world, a tree with two answers weighs the native preparation from the two modulators at the
 writer's raw score after its first write
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-02 13:15 Pacific, to this seat: "go on L8 - we will eventually derive
 the call on 2". Sib's links page, version 5, L8: "Would close it. Seeker's modules brought to ledger form and the
 links built in the ledger tree." This seat's research file of pass 334 (WriterShareRead, beside Seeker's tree),
 whose three statements this file restates in the ledger's tree. This seat's row 268
 (APFOne.EqualSumReadThm). Seeker's definitions and theorems carried at pass 341 (APFOne.Seeker.*).
status: PROVED, from the files named, under the hypotheses each theorem states: the four instruments are the one
 world's, and the carriers of s0 share a parity, as in row 268.
statement: in words.
 1. (seekers_equal_sum_is_the_equal_sum_weight_of_row_268) Seeker's equal-sum weight of a mixture is row 268's
    expression, half the real part of the sum of its four entries at the first two corners.
 2. (for_the_one_world_a_tree_with_two_answers_reads_the_writers_raw_score) For every sem whose four instruments
    are the one world's, every s0 whose carriers share a parity, and every epsilon above nought: the joint fragment
    has a measurement with exactly two answers such that, for every state x of gTwo and every y the writer's first
    write reaches after the common flight from x, the first answer weighs the native preparation from x's two
    modulators at most epsilon from the raw score of y, and the second at most epsilon from one less that score.
 3. (on_the_two_controls_the_first_answer_weighs_one_and_one_half) On Seeker's two controls, the first answer
    weighs the native preparation at most epsilon from 1 and from 1/2.
note: What it shows. The marks of B06's occupant at gTwo, through the native preparation, reach the quantum side's
 starts in the ledger's own tree: L8 is joined here as a theorem on named hypotheses. What it does not show. That
 the preparation, the packet, the flight, the score or the measurement is forced. They are Seeker's choices and
 this seat's, carried. Nothing here says a score or a weight is a probability. No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_after_the_common_flight_the_writers_first_write_leaves_the_raw_score_at_the_equal_sum_weight_of_the_native_preparation_carried_from_Seekers_tree
import Theorems.Thm_APFOne_for_the_one_world_where_the_carriers_share_a_parity_a_tree_with_two_answers_weighs_every_mixture_of_joints_near_its_equal_sum_weight

set_option autoImplicit false

namespace APFOne.WriterReadThm

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside APFOne.Seeker.TurnWriter
open APFOne.Seeker.TicksBeforePair (site)
open APFOne.Seeker.IndependentInlet APFSib.JointBridge

/-- **Seeker's equal-sum weight is row 268's expression.** -/
theorem seekers_equal_sum_is_the_equal_sum_weight_of_row_268 (s : JMix) :
    APFOne.Seeker.NativePreparation.equalSum s = ((rhoJ s 0 0 + rhoJ s 0 1 + rhoJ s 1 0 + rhoJ s 1 1).re) / 2 :=
  rfl

section TheOneWorld

open APFOne.Parity APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw APFSib.ResRetry
  APFSib.JointFrag APFSib.MTree APFSib.Fragment

/-- **For the one world, a tree with two answers reads the writer's raw score.** -/
theorem for_the_one_world_a_tree_with_two_answers_reads_the_writers_raw_score
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (s0 : Fin 4 → Sit) (hs0 : par (s0 0).2.2 = par (s0 1).2.2) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : (jointFragment sem oneWorldMeets s0).Ms) (o0 o1 : (jointFragment sem oneWorldMeets s0).Out m),
      o0 ≠ o1 ∧ (∀ o, o = o0 ∨ o = o1) ∧
      ∀ (x y : APFOne.St gTwo),
        step gTwo gTwo (writer site)
            (APFOne.Seeker.LoadedInlet.blank x.2 (APFOne.Seeker.LoadedInlet.fly (packet x))) y →
        |(jointFragment sem oneWorldMeets s0).weight (APFOne.Seeker.NativePreparation.original x)
            ((jointFragment sem oneWorldMeets s0).effectOf m o0) - APFOne.Seeker.RawWriteScore.score y| ≤ ε ∧
        |(jointFragment sem oneWorldMeets s0).weight (APFOne.Seeker.NativePreparation.original x)
            ((jointFragment sem oneWorldMeets s0).effectOf m o1) - (1 - APFOne.Seeker.RawWriteScore.score y)| ≤ ε := by
  obtain ⟨m, o0, o1, hne, hall, hw⟩ :=
    APFOne.EqualSumReadThm.for_the_one_world_where_the_carriers_share_a_parity_a_tree_with_two_answers_weighs_every_mixture_near_its_equal_sum_weight
      sem h0 h1 h2 h3 s0 hs0 ε hε
  refine ⟨m, o0, o1, hne, hall, fun x y write => ?_⟩
  rw [APFOne.Seeker.RawWriteScore.after_actual_writer x y write, seekers_equal_sum_is_the_equal_sum_weight_of_row_268]
  exact hw (APFOne.Seeker.NativePreparation.original x)

/-- **On the two controls, the first answer weighs 1 and 1/2.** -/
theorem on_the_two_controls_the_first_answer_weighs_one_and_one_half
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (s0 : Fin 4 → Sit) (hs0 : par (s0 0).2.2 = par (s0 1).2.2) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : (jointFragment sem oneWorldMeets s0).Ms) (o0 : (jointFragment sem oneWorldMeets s0).Out m),
      |(jointFragment sem oneWorldMeets s0).weight
          (APFOne.Seeker.NativePreparation.original (APFOne.Seeker.SibCoherentCarrier.control false))
          ((jointFragment sem oneWorldMeets s0).effectOf m o0) - 1| ≤ ε ∧
      |(jointFragment sem oneWorldMeets s0).weight
          (APFOne.Seeker.NativePreparation.original (APFOne.Seeker.SibCoherentCarrier.control true))
          ((jointFragment sem oneWorldMeets s0).effectOf m o0) - 1/2| ≤ ε := by
  obtain ⟨m, o0, _, _, _, hw⟩ :=
    APFOne.EqualSumReadThm.for_the_one_world_where_the_carriers_share_a_parity_a_tree_with_two_answers_weighs_every_mixture_near_its_equal_sum_weight
      sem h0 h1 h2 h3 s0 hs0 ε hε
  obtain ⟨hf, ht⟩ := APFOne.Seeker.NativePreparation.native_responses
  refine ⟨m, o0, ?_, ?_⟩
  · rw [← hf, seekers_equal_sum_is_the_equal_sum_weight_of_row_268]; exact (hw _).1
  · rw [← ht, seekers_equal_sum_is_the_equal_sum_weight_of_row_268]; exact (hw _).1

end TheOneWorld

end APFOne.WriterReadThm
