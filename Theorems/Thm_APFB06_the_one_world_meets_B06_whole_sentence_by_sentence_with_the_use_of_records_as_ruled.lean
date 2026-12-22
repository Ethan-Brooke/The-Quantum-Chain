/-
APF Foundation Ledger, research row (session EthanBrooke-01WrrBvu, the builder, 2026-12-21; not gated, not reviewed)
name: APFB06_the_one_world_meets_B06_whole_sentence_by_sentence_with_the_use_of_records_as_ruled
title: The one world meets B06 whole
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-12-21 16:02 Pacific: "Yes", to "Shall I take B06's form next?". FOUNDATION_INPUTS revision
 2026-12-21.1, B06 current_wording, its terms, and its amendment_20261120. The author's calls 13 to 22 of 2026-11-27;
 R3 and call C of 2026-11-28; the second audit report of 2026-11-28, Task C; record 234. Rows of the reduced B06.
status: PROVED (standard axioms) of the supplied one world, through the form certified on 27 November.
statement: in words. The one world, with its occupant carrying the tied pair's record and the modulator's side and with
 the use of records read as ruled (call 15), meets every sentence of B06. It meets the last one read wide, so it does not
 by itself tell the two readings apart.
note: a consistency statement on supplied data.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFB06_B06_sentence_by_sentence_what_it_gives_how_it_stands_to_the_form_certified_on_27_November_and_when_the_readings_of_its_last_sentence_agree
import Theorems.Thm_APFOne_with_actual_use_using_a_record_can_fail_and_the_one_world_still_meets_every_declared_form_and_the_proposed_reduced_B06_at_both_occupants

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFOne

namespace APFB06.SentenceBySentence

/-- **The one world meets B06, whole,** with its occupant carrying the tied pair's record and the modulator's side, and
with the use of records read as ruled (call 15). -/
theorem the_one_world_meets_B06 (C : NNReal) (hC : 1 ≤ C) (p0 : V3) :
    B06 (Record := Rec) step resource calibration (cap C)
      (fun g => physicalDomain (InClass C g) (Delta g)
        (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g))
      protocols
      (fun g => extensionalJoint (maint g)
        (fun p s t => suff g p s (taskEquiv (InClass C g) (Delta g)
          (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g) t))
        (fun p t s => usesActual g p (taskEquiv (InClass C g) (Delta g)
          (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g) t) s))
      (actualJoint C (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC) p0) keptFrag
      (fun g p s t => suff g p s (taskEquiv (InClass C g) (Delta g)
        (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g) t))
      (fun g p t s => usesActual g p (taskEquiv (InClass C g) (Delta g)
        (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g) t) s)
      (fun _ _ => True) (fun _ => 1) :=
  the_certified_form_gives_B06 _ _ _ _ _ _ _ _ _ _ _ _ _
    (the_one_world_meets_the_proposed_form_with_actual_use C hC p0)

end APFB06.SentenceBySentence
