/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_the_closing_theorem_on_rank_four_called_from_the_two_clauses_the_joints_representation_and_the_instruments_alone_with_no_call_of_the_theorem_of_record
title: The closing theorem on rank four, called from the two clauses, the joint's representation and the
 instruments alone, with no call of the theorem of record
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 16:13 Pacific: "proceed", to this seat's line "Next I type L6's clean closing
 theorem and try L7's row." L6 of this seat's page MISSING_LINKS, version 1. This seat's row 265 (the
 measurement clause on all four numbers; the closing statement) and its effect clause (OneWorldEffThm). The
 builder's JointFarEnd pair (the joint meets the far end as ruled given its two clauses, with meetings read and
 with meetings held or read), his JointKPU (the one world's four instruments exist), and two lemmas of his row
 262 (measurement_clause_of_trees_near_on_all_four_numbers, held_measurement_clause_of_read).
status: PROVED. No new mathematics. Each statement is one already on file, proved again by calls that do not
 pass through row 217.
statement: in words.
 1. (the first) For every sem whose four instruments are the one world's, at every s0 whose carriers share a
    parity: given the read world's measurement clause, the joint fragment with meetings read, and the one with
    meetings held or read, each meet StrongTargetAsRuled. It is the builder's row 262, item
    the_assembly_on_rank_four_given_the_read_worlds_measurement_clause, word for word.
 2. (the second) The same with no clause assumed. It is row 265's third item, word for word.
 3. (the last) The one world's four instruments exist; a start whose carriers share a parity exists; and for
    every sem with those instruments, at every s0 whose carriers share a parity, item 2 holds. It is row 265's
    last item, word for word.
note: Why it is typed. Row 217 states the theorem of record, the instruments' existence and the far end given
 the two clauses as one statement. Rows 262 and 265 take its later parts, so a walk of what they rest on shows
 the whole of the record under them, though neither uses it. Here the instruments come from JointKPU, the far
 end from the JointFarEnd pair, and the clauses from their own rows, so a walk of item 3 shows what the closing
 statement rests on and no more. Nothing in rows 217, 262 or 265 is wrong, and none is replaced. Limits that
 stay are row 265's: only the one world's rule of meeting; only where the carriers share a parity; rank four;
 whatever StrongTargetAsRuled leaves as a named condition stays so. Not said: that a weight is a probability;
 anything of the inputs. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_for_the_one_world_where_the_carriers_share_a_parity_trees_come_near_every_measurement_on_rank_four_so_the_joint_meets_the_far_end_as_ruled_with_meetings_read_and_held

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.LabelTree
open APFOne.Parity APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
  APFSib.ResRetry APFSib.JointBridge APFSib.JointFrag APFSib.JointFragH APFSib.PrepProg APFSib.HoldWorld

namespace APFSib.CleanClosingThm

/-- **The assembly given the read world's measurement clause, with no call of row 217.** The effect clause
from its own row, the far end from the JointFarEnd pair, and the held world's measurement clause from the read
world's. -/
theorem the_assembly_on_rank_four_given_the_read_worlds_measurement_clause_from_the_joints_representation
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (s0 : Fin 4 → Sit) (hs0 : par (s0 0).2.2 = par (s0 1).2.2)
    (hM : ∀ (k : ℕ) (Es : Fin k → Matrix (Fin 4) (Fin 4) ℂ), (∀ i, APFTarget.PosContraction (Es i)) →
      (∑ i, Es i) = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ (m : (jointFragment sem oneWorldMeets s0).Ms) (σ : (jointFragment sem oneWorldMeets s0).Out m ≃ Fin k),
        ∀ o, APFTarget.Near ε (Matrix.of fun k' l =>
          jointEffOp ((jointFragment sem oneWorldMeets s0).effectOf m o).1
            ((jointFragment sem oneWorldMeets s0).effectOf m o).2 (corners.symm k') (corners.symm l))
          (Es (σ o))) :
    APFTarget.StrongTargetAsRuled (jointFragment sem oneWorldMeets s0) (jointProcs sem oneWorldMeets s0) ∧
      APFTarget.StrongTargetAsRuled (jointFragmentH sem oneWorldMeets s0) (jointProcsH sem oneWorldMeets s0) := by
  obtain ⟨hE, hEH⟩ :=
    APFSib.OneWorldEffThm.for_the_one_world_the_effect_clause_holds_on_rank_four_with_meetings_read_and_with_meetings_held_or_read
      sem h0 h1 h2 s0 hs0
  exact ⟨APFOne.JointFarEnd.the_joint_fragment_meets_the_far_end_as_ruled_given_its_effect_and_measurement_clauses
      sem h0 h1 h2 h3 s0 hs0 hE hM,
    APFOne.JointFarEnd.the_held_worlds_joint_fragment_meets_the_far_end_as_ruled_given_its_effect_and_measurement_clauses
      sem h0 h1 h2 h3 s0 hs0 hEH (APFOne.AssemblyEightThm.held_measurement_clause_of_read s0 hM)⟩

/-- **The far end as ruled with no clause assumed, with no call of row 217.** -/
theorem for_the_one_world_where_the_carriers_share_a_parity_the_joint_meets_the_far_end_as_ruled_on_rank_four_from_the_joints_representation
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (s0 : Fin 4 → Sit) (hs0 : par (s0 0).2.2 = par (s0 1).2.2) :
    APFTarget.StrongTargetAsRuled (jointFragment sem oneWorldMeets s0) (jointProcs sem oneWorldMeets s0) ∧
      APFTarget.StrongTargetAsRuled (jointFragmentH sem oneWorldMeets s0) (jointProcsH sem oneWorldMeets s0) :=
  the_assembly_on_rank_four_given_the_read_worlds_measurement_clause_from_the_joints_representation
    sem h0 h1 h2 h3 s0 hs0
    (APFOne.AssemblyEightThm.measurement_clause_of_trees_near_on_all_four_numbers s0
      (APFSib.MeasureClauseThm.for_the_one_world_trees_come_near_every_measurement_on_rank_four_on_all_four_numbers
        sem h0 h1 h2 h3 s0 hs0))

/-- **The closing statement, with no call of row 217.** The one world's four instruments exist; a start whose
carriers share a parity exists; and for every sem with those instruments, at every s0 whose carriers share a
parity, the joint fragment meets the far end as ruled on rank four, with meetings read and with meetings held or
read. -/
theorem the_one_worlds_instruments_exist_and_with_them_where_the_carriers_share_a_parity_the_joint_meets_the_far_end_as_ruled_on_rank_four_from_the_joints_representation :
    (∃ sem : (s : Sit) → Fin 4 → Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) ∧
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)) ∧
    (∃ s0 : Fin 4 → Sit, par (s0 0).2.2 = par (s0 1).2.2) ∧
    ∀ sem : (s : Sit) → Fin 4 → Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) →
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) →
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) →
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s) →
      ∀ s0 : Fin 4 → Sit, par (s0 0).2.2 = par (s0 1).2.2 →
        APFTarget.StrongTargetAsRuled (jointFragment sem oneWorldMeets s0) (jointProcs sem oneWorldMeets s0) ∧
          APFTarget.StrongTargetAsRuled (jointFragmentH sem oneWorldMeets s0)
            (jointProcsH sem oneWorldMeets s0) := by
  refine ⟨?_, ⟨fun _ => (false, 0, ⟨0, 0, 0⟩), rfl⟩, fun sem h0 h1 h2 h3 s0 hs0 =>
    for_the_one_world_where_the_carriers_share_a_parity_the_joint_meets_the_far_end_as_ruled_on_rank_four_from_the_joints_representation
      sem h0 h1 h2 h3 s0 hs0⟩
  obtain ⟨sem, h0, h1, h2, h3, -⟩ :=
    APFOne.JointKPU.for_the_one_world_the_joint_fragment_meets_KProcessUnitary_with_meetings_read_and_with_meetings_held_or_read
  exact ⟨sem, h0, h1, h2, h3⟩

end APFSib.CleanClosingThm
