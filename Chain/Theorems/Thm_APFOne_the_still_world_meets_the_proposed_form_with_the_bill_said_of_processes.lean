/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFOne_the_still_world_meets_the_proposed_form_with_the_bill_said_of_processes
title: The still world meets the proposed form of the reduced B06 with the bill said of every process
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 14:55 Pacific: "File this as the close-out plan and start"; the plan
 (Amendment F, item 1), the from-the-inputs check as put to him at 11:57 and in this seat's advice on the point of
 order: re-run the world where nothing moves against inputs revision 2026-11-20.2. FOUNDATION_INPUTS at
 2026-11-20.2 (sha256 05c831bf...), its six commitments. The mark world of Paper 6 and its files of passes 95 to 99,
 from which this file is made.
status: Every statement is about the SUPPLIED still world (and, in the last file, the SUPPLIED mark world). Nothing is
 derived from the inputs. The form of the reduced B06 is the proposed form on file, PROPOSED_NOT_CERTIFIED. Theorem
 names are kept as in the mark world's files; here they are said of the still world, in namespace APFOne.StillWorld.
statement: in words.
 1. Every word bills one unit for each record its fragments keep.
 2. The still world meets the proposed form with the bill said of processes.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes
import Theorems.Thm_APFOne_the_still_world_meets_the_proposed_form_of_the_reduced_B06_on_words

set_option autoImplicit false
open Function
open APFPaper1.Continuation APFPaper1.NarrowOnWords APFPaper1.Source APFPaper5.K1 APFPaper5.K2
open APFPaper6.TurnRule3

namespace APFOne.StillWorld

/-- Every word of this world, protocol or not, bills one unit for each record its fragments keep. -/
theorem every_word_bills_one_unit_a_record (g : Fin 3) (w : WordFrom Fr g) :
    ((calibration g (resource g w) : NNReal) : ℝ) =
      1 * ((keptByFragments (Rec := fun _ => Rc) keptFrag g w.2).card : ℝ) := by
  show ((((keptByFragments (Rec := fun _ => Rc) keptFrag g w.2).card : ℕ) : NNReal) : ℝ) =
    1 * (((keptByFragments (Rec := fun _ => Rc) keptFrag g w.2).card : ℕ) : ℝ)
  simp

/-- The place with three marks meets the reduced B06 with the bill said of every process. -/
theorem the_mark_world_meets_the_proposed_form_with_the_bill_said_of_processes :
    APFB06.AmendedB06_proposed_bill_on_processes (Record := fun _ => Rc) step resource calibration
      cap (fun g => APFB06.physicalDomain (InClass g) (Delta g) (each_distinction_respects g))
      protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s
          (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t))
        (fun p t s => uses g p
          (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t) s))
      (actualJoint each_distinction_respects) keptFrag
      (fun g p s t => suff g p s
        (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t))
      (fun g p t s => uses g p
        (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t) s)
      (fun _ _ => True) (fun _ => 1) := by
  have h := the_mark_world_meets_the_proposed_form_of_the_reduced_B06
  refine ⟨h.1, fun g => ?_, fun g W x y hk hex f hf =>
    a_closed_word_that_keeps_no_record_changes_no_distinction_of_its_context g W x y hk hex f hf⟩
  obtain ⟨h5, h6, _, h8⟩ := h.2 g
  exact ⟨h5, h6, one_pos, every_word_bills_one_unit_a_record g, h8⟩

end APFOne.StillWorld
