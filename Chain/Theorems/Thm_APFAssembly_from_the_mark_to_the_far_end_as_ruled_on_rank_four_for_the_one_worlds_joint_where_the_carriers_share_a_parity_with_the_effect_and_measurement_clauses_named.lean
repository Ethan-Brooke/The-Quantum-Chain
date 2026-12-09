/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 319, 2026-11-30; not gated, not reviewed)
name: APFAssembly_from_the_mark_to_the_far_end_as_ruled_on_rank_four_for_the_one_worlds_joint_where_the_carriers_share_a_parity_with_the_effect_and_measurement_clauses_named
title: The assembly on rank four. From the mark to the far end as ruled, for the one world's joint where the carriers
 share a parity, with the effect and measurement clauses named
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Amendment F, item 4, the assembly theorem (the author, 2026-11-28 14:55). The author,
 2026-11-30 19:52 Pacific: "Proceed". Sib's MSG_323 (19:44). Row 85, the theorem of record, as it stands. Row 175, the
 assembly on rank two at every situation. Row 215 (pass 318) for the one world's instruments; this pass's
 APFOne.JointFarEnd.
status: PROVED, from the files named, with two named hypotheses per fragment. Every statement is about the SUPPLIED
 world of record under the tube form (the quarter-turn one world). Nothing is derived from the inputs.
statement: in words.
 1. The theorem of record (row 85), as it stands, written by type_of% so it is that statement exactly.
 2. There is a sem whose instruments' operators and next situations are exactly the one world's clean gadget,
    x-reading, quarter word and weak gadget.
 3. For every such sem, at every s0 whose two carriers' places share a parity, under the meeting rule of one place
    and one context: given the effect clause and the measurement clause of the closure reading on the named
    representation of rank four, the joint fragment meets the far end as ruled (StrongTargetAsRuled): a sound
    representation of rank four, item (vi), the closure reading of saturation, and KProcessUnitary. This holds with
    meetings read, and with meetings held or read, each on its own representation.
note: The two clauses on each fragment are open, named as hypotheses, and are not discharged; they are Sib's. Across
 parity, row 182 shows no tree comes near CNOT. No lane. No claim that the transfer is forced, that the carrier gap
 is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
 Nothing here says a weight is a probability.
-/
import Theorems.Thm_APFOne_for_the_one_world_where_the_carriers_share_a_parity_trees_come_near_each_gate_and_the_joint_on_its_named_representation_meets_the_far_end_as_ruled_given_two_clauses
import Theorems.Thm_APFRecord_the_one_theorem_of_record_clause_by_clause_restated_with_the_full_Choi_corner_at_every_two_places_and_the_gap_lines_worded_as_calls_37_to_43_read_them

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw APFOne.Parity
  APFSib.JointBridge APFSib.JointFrag APFSib.JointFragH APFSib.ResRetry

namespace APFAssembly

/-- **The assembly on rank four for the one world's joint.** The theorem of record; the one world's instruments
exist; and for every sem with them, at every s0 whose carriers share a parity, given the effect and measurement
clauses on the named representation, the joint fragment meets the far end as ruled, with meetings read and with
meetings held or read. -/
theorem from_the_mark_to_the_far_end_as_ruled_on_rank_four_for_the_one_worlds_joint :
    (type_of% APFRecord.the_one_world_of_record_under_the_tube_form_clause_by_clause_K1_to_K5_restated_with_the_full_Choi_corner) ∧
    (∃ sem : (s : Sit) → Fin 4 → Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) ∧
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)) ∧
    ∀ sem : (s : Sit) → Fin 4 → Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) →
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) →
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) →
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s) →
      ∀ s0 : Fin 4 → Sit, par (s0 0).2.2 = par (s0 1).2.2 →
      ((∀ E : Matrix (Fin 4) (Fin 4) ℂ, APFTarget.PosContraction E → ∀ ε : ℝ, 0 < ε →
          ∃ x : (jointFragment sem oneWorldMeets s0).Ef,
            APFTarget.Near ε (Matrix.of fun k l => jointEffOp x.1 x.2 (corners.symm k) (corners.symm l)) E) →
        (∀ (k : ℕ) (Es : Fin k → Matrix (Fin 4) (Fin 4) ℂ), (∀ i, APFTarget.PosContraction (Es i)) →
          (∑ i, Es i) = 1 → ∀ ε : ℝ, 0 < ε →
          ∃ (m : (jointFragment sem oneWorldMeets s0).Ms) (σ : (jointFragment sem oneWorldMeets s0).Out m ≃ Fin k),
            ∀ o, APFTarget.Near ε (Matrix.of fun k' l =>
              jointEffOp ((jointFragment sem oneWorldMeets s0).effectOf m o).1
                ((jointFragment sem oneWorldMeets s0).effectOf m o).2 (corners.symm k') (corners.symm l))
              (Es (σ o))) →
        APFTarget.StrongTargetAsRuled (jointFragment sem oneWorldMeets s0) (jointProcs sem oneWorldMeets s0)) ∧
      ((∀ E : Matrix (Fin 4) (Fin 4) ℂ, APFTarget.PosContraction E → ∀ ε : ℝ, 0 < ε →
          ∃ x : (jointFragmentH sem oneWorldMeets s0).Ef,
            APFTarget.Near ε (Matrix.of fun k l => jointEffOpH x.1 x.2 (corners.symm k) (corners.symm l)) E) →
        (∀ (k : ℕ) (Es : Fin k → Matrix (Fin 4) (Fin 4) ℂ), (∀ i, APFTarget.PosContraction (Es i)) →
          (∑ i, Es i) = 1 → ∀ ε : ℝ, 0 < ε →
          ∃ (m : (jointFragmentH sem oneWorldMeets s0).Ms)
            (σ : (jointFragmentH sem oneWorldMeets s0).Out m ≃ Fin k),
            ∀ o, APFTarget.Near ε (Matrix.of fun k' l =>
              jointEffOpH ((jointFragmentH sem oneWorldMeets s0).effectOf m o).1
                ((jointFragmentH sem oneWorldMeets s0).effectOf m o).2 (corners.symm k') (corners.symm l))
              (Es (σ o))) →
        APFTarget.StrongTargetAsRuled (jointFragmentH sem oneWorldMeets s0) (jointProcsH sem oneWorldMeets s0)) := by
  obtain ⟨sem, h0, h1, h2, h3, -⟩ :=
    APFOne.JointKPU.for_the_one_world_the_joint_fragment_meets_KProcessUnitary_with_meetings_read_and_with_meetings_held_or_read
  exact ⟨APFRecord.the_one_world_of_record_under_the_tube_form_clause_by_clause_K1_to_K5_restated_with_the_full_Choi_corner,
    ⟨sem, h0, h1, h2, h3⟩, fun sem h0 h1 h2 h3 s0 hs0 =>
      ⟨APFOne.JointFarEnd.the_joint_fragment_meets_the_far_end_as_ruled_given_its_effect_and_measurement_clauses sem h0 h1 h2 h3 s0 hs0,
        APFOne.JointFarEnd.the_held_worlds_joint_fragment_meets_the_far_end_as_ruled_given_its_effect_and_measurement_clauses
          sem h0 h1 h2 h3 s0 hs0⟩⟩

end APFAssembly
