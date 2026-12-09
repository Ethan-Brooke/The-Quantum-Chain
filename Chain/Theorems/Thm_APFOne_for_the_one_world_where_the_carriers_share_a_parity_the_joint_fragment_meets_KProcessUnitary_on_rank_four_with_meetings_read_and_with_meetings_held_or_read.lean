/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 318, 2026-11-30; not gated, not reviewed)
name: APFOne_for_the_one_world_where_the_carriers_share_a_parity_the_joint_fragment_meets_KProcessUnitary_on_rank_four_with_meetings_read_and_with_meetings_held_or_read
title: For the one world, where the carriers share a parity, the joint fragment meets KProcessUnitary on rank four,
 with meetings read and with meetings held or read
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 18:52 Pacific: "Proceed". Sib's theorem of 18:52
 (APFSib.WalkHomeThm, for_the_one_world_given_the_walk_home_the_joint_fragment_meets_KProcessUnitary_with_meetings_
 read_and_with_meetings_held_or_read), cited and left as filed. This pass's walk home (APFOne.HomeThm.the_walk_home).
status: THEOREM, from the files named.
statement:
 1. for_the_one_world_the_joint_fragment_meets_KProcessUnitary_with_meetings_read_and_with_meetings_held_or_read:
    there is a semantics of the one world's four instruments (the gadget, the x-reading, the quarter word and the
    weak gadget) such that at every s0 whose two carriers share a parity, under the meeting rule of one place and
    one context, the joint fragment of the world whose meetings are read, and that of the world whose meetings are
    held or read, each have a sound representation of rank four with item (vi), the state clause and
    KProcessUnitary.
note: This discharges the one hypothesis of Sib's theorem of 18:52 by this pass's walk home; nothing else is added.
 It is for the one world's model and its joint fragment at starts whose carriers share a parity; across parity, pass
 308 shows no tree comes near CNOT. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_from_every_start_a_helpers_walk_home_ends_at_any_context_and_place_with_one_weight_above_nought_and_every_other_number_stays
import Theorems.Thm_APFSib_for_the_one_world_given_the_walk_home_the_joint_fragment_meets_KProcessUnitary_on_rank_four_with_meetings_read_and_with_meetings_held_or_read

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm APFSib.CZResource APFSib.ResRetry
  APFSib.HelperProg APFSib.HelperProgThm APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw APFOne.Parity
  APFPaper6.MarkGrid APFPaper6.TurnRule3

namespace APFOne.JointKPU

/-- **For the one world, where the carriers share a parity, the joint fragment meets KProcessUnitary on rank four,
with meetings read and with meetings held or read.** Sib's theorem of 18:52, with its hypothesis, the walk home,
discharged by `APFOne.HomeThm.the_walk_home`. -/
theorem for_the_one_world_the_joint_fragment_meets_KProcessUnitary_with_meetings_read_and_with_meetings_held_or_read :
    ∃ sem : (s : Sit) → Fin 4 → Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) ∧
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s) ∧
      ∀ s0 : Fin 4 → Sit, par (s0 0).2.2 = par (s0 1).2.2 →
        (∃ R : APFTarget.SoundRep (APFSib.JointFrag.jointFragment sem oneWorldMeets s0), R.n = 4 ∧
          APFTarget.ProcessRep R (APFSib.JointFrag.jointProcs sem oneWorldMeets s0) ∧
          (∀ ρ : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.Density ρ → ∀ ε : ℝ, 0 < ε →
            ∃ s, APFTarget.Near ε (R.ρ s) ρ) ∧
          APFTarget.KProcessUnitary R (APFSib.JointFrag.jointProcs sem oneWorldMeets s0)) ∧
        (∃ R : APFTarget.SoundRep (APFSib.JointFragH.jointFragmentH sem oneWorldMeets s0), R.n = 4 ∧
          APFTarget.ProcessRep R (APFSib.JointFragH.jointProcsH sem oneWorldMeets s0) ∧
          (∀ ρ : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.Density ρ → ∀ ε : ℝ, 0 < ε →
            ∃ s, APFTarget.Near ε (R.ρ s) ρ) ∧
          APFTarget.KProcessUnitary R (APFSib.JointFragH.jointProcsH sem oneWorldMeets s0)) := by
  obtain ⟨sem, h0, h1, h2, h3, hmain⟩ :=
    APFSib.WalkHomeThm.for_the_one_world_given_the_walk_home_the_joint_fragment_meets_KProcessUnitary_with_meetings_read_and_with_meetings_held_or_read
  exact ⟨sem, h0, h1, h2, h3,
    hmain (fun i hi c P => APFOne.HomeThm.the_walk_home sem h1 h2 oneWorldMeets i hi c P)⟩

end APFOne.JointKPU
