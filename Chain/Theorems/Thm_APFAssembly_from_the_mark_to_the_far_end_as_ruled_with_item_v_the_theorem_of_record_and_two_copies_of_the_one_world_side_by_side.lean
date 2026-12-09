/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 306, 2026-11-30; not gated, not reviewed)
name: APFAssembly_from_the_mark_to_the_far_end_as_ruled_with_item_v_the_theorem_of_record_and_two_copies_of_the_one_world_side_by_side
title: The assembly with item (v). From the mark to the far end as ruled: the theorem of record, and two copies of the
 one world side by side meeting the far end as ruled at each part, with item (v) and KTensor on one representation per
 part
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Amendment F, item 4, the assembly theorem (the author, 2026-11-28 14:55). The author,
 2026-11-30 06:42 ("Yes", processes) and 07:09 ("Consult the physics - answer is obvious", composites, read by Sib as
 two pairs side by side). Row 85, the theorem of record, as it stands. Row 175, the assembly without item (v). Row 177,
 two_copies_of_the_one_world_meet_the_far_end_as_ruled_at_each_part_with_item_v_and_KTensor.
status: PROVED, from the files named. Every statement is about the SUPPLIED world of record under the tube form (the
 quarter-turn one world), with Sib's supplied reading that two pairs which do not meet run each on its own carrier's
 factor. Nothing is derived from the inputs.
statement: in words.
 1. The theorem of record (row 85), as it stands, by type_of%.
 2. For the one world there are instruments at every situation whose operators and next situations are exactly its
    clean gadget, x-reading, quarter word and weak gadget. With them:
    - at every situation s0, the fragment of their labelled trees, with the process trees as processes, meets the far
      end as ruled (StrongTargetAsRuled);
    - for any two situations, two copies side by side have a composite representation with KTensor. Each of its
      parts, of rank two, meets item (vi), the closure reading of saturation and KProcessUnitary.
note: Row 118's shape (one representation meeting the closure reading, the unitary closure and item (v)) is met per
 part. The joint fragment's own saturation on rank four is not claimed. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses,
 is discharged. Nothing here says a weight is a probability.
-/
import Theorems.Thm_APFRecord_the_one_theorem_of_record_clause_by_clause_restated_with_the_full_Choi_corner_at_every_two_places_and_the_gap_lines_worded_as_calls_37_to_43_read_them
import Theorems.Thm_APFOne_two_copies_of_the_one_world_side_by_side_meet_the_far_end_as_ruled_at_each_part_with_item_v_and_KTensor_on_one_representation_per_part

set_option autoImplicit false
open APFPaper6.TurnRule3 APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw APFSib.WeakGadget

namespace APFAssembly

/-- The assembly with item (v): the theorem of record, and two copies of the one world side by side meeting the far
end as ruled at each part, with KTensor on one representation per part. -/
theorem from_the_mark_to_the_far_end_as_ruled_with_item_v_for_the_one_world :
    (type_of% APFRecord.the_one_world_of_record_under_the_tube_form_clause_by_clause_K1_to_K5_restated_with_the_full_Choi_corner) ∧
    ∃ sem : (s : Sit) → Fin 4 → APFSib.Fragment.Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) ∧
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = worldWeak s) ∧
      (∀ s0 : Sit, APFTarget.StrongTargetAsRuled (APFSib.Measure.ltreeFragment (fun _ => Fin 4) sem s0)
        (APFOne.TreeMix.treeProcs s0)) ∧
      ∀ s01 s02 : Sit,
        ∃ C : APFTarget.CompositeRep (APFSib.TwoPairs.twoPairs (fun _ => Fin 4) sem s01 (fun _ => Fin 4) sem s02),
          APFTarget.KTensor C ∧ C.RA.n = 2 ∧ C.RB.n = 2 ∧
          (APFTarget.ProcessRep C.RA (APFOne.TreeMix.treeProcs s01) ∧ APFTarget.KSaturationClosure C.RA ∧
            APFTarget.KProcessUnitary C.RA (APFOne.TreeMix.treeProcs s01)) ∧
          (APFTarget.ProcessRep C.RB (APFOne.TreeMix.treeProcs s02) ∧ APFTarget.KSaturationClosure C.RB ∧
            APFTarget.KProcessUnitary C.RB (APFOne.TreeMix.treeProcs s02)) :=
  ⟨APFRecord.the_one_world_of_record_under_the_tube_form_clause_by_clause_K1_to_K5_restated_with_the_full_Choi_corner,
    APFOne.TwoCopies.two_copies_of_the_one_world_meet_the_far_end_as_ruled_at_each_part_with_item_v_and_KTensor⟩

end APFAssembly
