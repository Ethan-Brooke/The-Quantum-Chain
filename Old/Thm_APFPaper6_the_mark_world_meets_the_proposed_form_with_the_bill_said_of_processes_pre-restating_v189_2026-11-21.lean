/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_the_mark_world_meets_the_proposed_form_with_the_bill_said_of_processes
title: The place with three marks meets the reduced B06 with its seventh sentence said of every process: every word of that world bills one unit for each record its fragments keep
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. As the header of Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes
 lists. This seat's Def_APFPaper6_MarkAndMaking: resource (a word's resource is the records its
 fragments keep) and calibration (one unit a record), read in full. This seat's
 Thm_APFPaper6_the_mark_world_meets_the_proposed_form_of_the_reduced_B06 and
 Thm_APFPaper6_the_mark_world_meets_the_proposed_form_of_the_reduced_B06_on_words (pass 96), whose
 theorems are used.
status: PROVED of SUPPLIED data. A consistency statement: the form has a world. In that world the
 bill of a word was built as the number of records it keeps (pass 86), so the seventh sentence said
 of processes holds there by construction. SUPPLIED and not ruled: every distinction of a context
 counts as tested; epsilon is one unit in every context.
consumes_inputs: none as hypotheses.
statement:
 - (every_word_bills_one_unit_a_record)
 - (the_mark_world_meets_the_proposed_form_with_the_bill_said_of_processes)
not claimed: that the proposed form is faithful to the sentences or is a declared form; that a world
 exists which meets the form of pass 96 and not this one (not typed); that a world on the grid or
 with two ways meets the form. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes
import Theorems.Thm_APFPaper6_the_mark_world_meets_the_proposed_form_of_the_reduced_B06_on_words

set_option autoImplicit false
open Function
open APFPaper1.Continuation APFPaper1.NarrowOnWords APFPaper1.Source APFPaper5.K1 APFPaper5.K2
open APFPaper6.TurnRule3

namespace APFPaper6.MarkWorld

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

end APFPaper6.MarkWorld
