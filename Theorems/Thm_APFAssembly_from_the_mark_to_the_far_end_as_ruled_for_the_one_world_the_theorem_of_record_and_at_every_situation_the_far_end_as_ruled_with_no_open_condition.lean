/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 305, 2026-11-30; not gated, not reviewed)
name: APFAssembly_from_the_mark_to_the_far_end_as_ruled_for_the_one_world_the_theorem_of_record_and_at_every_situation_the_far_end_as_ruled_with_no_open_condition
title: The assembly for the one world. From the mark to the far end as ruled: the theorem of record, and at every
 situation the far end as ruled, with no open condition
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Amendment F, item 4, the assembly theorem (the author, 2026-11-28 14:55). The author,
 2026-11-30 06:42 Pacific: "Yes" (RULING of 06:45, a process of the one world includes a steered tree of its
 instruments). Row 85, the theorem of record, as it stands. Row 118, the assembly of 11-28 for the world of record,
 whose last part named the effect clause, the measurement clause and the unitary closure as open hypotheses. Pass 305,
 the_one_world_meets_the_far_end_as_ruled, which rests on Sib's rows 158 to 160, 165, 166, 171 and 115 and this seat's
 rows 167, 173 and 117.
status: PROVED, from the files named; no hypothesis. Every statement is about the SUPPLIED world of record under the
 tube form (the quarter-turn one world). Nothing is derived from the inputs.
statement: in words.
 1. The theorem of record (row 85), as it stands. It is written here as that theorem's own statement, by type_of%, so
    it is that statement exactly and is not restated.
 2. For the one world there are instruments at every situation whose operators and next situations are exactly its
    clean gadget, x-reading, quarter word and weak gadget. At every situation s0, the fragment of their labelled trees,
    with the process trees at s0 as its processes, meets the far end as ruled (StrongTargetAsRuled):
    - a sound representation of rank two;
    - item (vi), each process acting through a Kraus family summing to one;
    - the closure reading of saturation: effects, states and measurements of every number of outcomes;
    - KProcessUnitary: every unitary is approached by a process.
note: Row 118's open conditions are met for the one world. The world's motion is SUPPLIED, as the author ruled
 (2026-11-28 15:21). Its instruments are words of the world, its mixtures are of raw states only (15:49), and its
 processes are steered trees whose outcomes are summed (2026-11-30 06:42). No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged. Nothing here says a weight is a probability.
-/
import Theorems.Thm_APFRecord_the_one_theorem_of_record_clause_by_clause_restated_with_the_full_Choi_corner_at_every_two_places_and_the_gap_lines_worded_as_calls_37_to_43_read_them
import Theorems.Thm_APFOne_a_process_tree_acts_on_a_mixture_through_the_operators_along_its_leaves_and_at_every_situation_the_one_world_meets_the_far_end_as_ruled

set_option autoImplicit false
open APFPaper6.TurnRule3 APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw APFSib.WeakGadget

namespace APFAssembly

/-- The assembly for the one world: the theorem of record, and at every situation the far end as ruled. -/
theorem from_the_mark_to_the_far_end_as_ruled_for_the_one_world :
    (type_of% APFRecord.the_one_world_of_record_under_the_tube_form_clause_by_clause_K1_to_K5_restated_with_the_full_Choi_corner) ∧
    ∃ sem : (s : Sit) → Fin 4 → APFSib.Fragment.Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) ∧
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = worldWeak s) ∧
      ∀ s0 : Sit, APFTarget.StrongTargetAsRuled (APFSib.Measure.ltreeFragment (fun _ => Fin 4) sem s0)
        (APFOne.TreeMix.treeProcs s0) :=
  ⟨APFRecord.the_one_world_of_record_under_the_tube_form_clause_by_clause_K1_to_K5_restated_with_the_full_Choi_corner,
    APFOne.TreeMixThm.the_one_world_meets_the_far_end_as_ruled⟩

end APFAssembly
