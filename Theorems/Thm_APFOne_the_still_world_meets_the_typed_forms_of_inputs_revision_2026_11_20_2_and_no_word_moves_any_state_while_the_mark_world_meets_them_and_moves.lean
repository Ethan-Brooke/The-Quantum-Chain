/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFOne_the_still_world_meets_the_typed_forms_of_inputs_revision_2026_11_20_2_and_no_word_moves_any_state_while_the_mark_world_meets_them_and_moves
title: The still world meets the typed forms of every commitment of inputs revision 2026-11-20.2 and no word moves any raw state, while the mark world meets the same forms and something moves. So motion is not settled by those forms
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
 1. The still world meets: the eight declared forms as of 2026-10-04.1, which include the forms of B01, B04, B07a and
    B07b; B02 with its second sentence; and the proposed form of the reduced B06 with the bill said of every process.
    And no word moves any raw state.
 2. The mark world meets the same forms, and in each context a protocol that keeps a record moves a raw state.
 3. So the typed forms of revision 2026-11-20.2 do not settle whether anything moves.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_still_world_meets_the_proposed_form_with_the_bill_said_of_processes
import Theorems.Thm_APFPaper6_the_mark_world_meets_the_proposed_form_with_the_bill_said_of_processes

set_option autoImplicit false
open APFPaper1.Continuation APFPaper1.NarrowOnWords APFPaper1.Source
open APFPaper6.TurnRule3

namespace APFOne.StillWorld

/-- The still world meets the typed forms of every commitment of inputs revision 2026-11-20.2, and no
word moves any raw state. -/
theorem the_still_world_meets_the_typed_forms_of_revision_2026_11_20_2_and_nothing_moves :
    EightHold each_distinction_respects ∧
    APFB02.B02SourceMeaning_r2 (Context := Fin 3) (X := fun _ => St)
      (Q := fun g => WordFrom Fr g) (P := fun g => {p : WordFrom Fr g // p ∈ protocols g})
      (Record := fun _ => Rc) InClass Delta maint suff uses ∧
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
      (fun _ _ => True) (fun _ => 1) ∧
    (∀ (g h : Fin 3) (W : Word Fr g h) (x y : St), Executes step W x y → y = x) :=
  ⟨the_mark_world_meets_the_eight_declared_forms, the_mark_world_meets_B02_with_its_second_sentence,
    the_mark_world_meets_the_proposed_form_with_the_bill_said_of_processes,
    fun _ _ W x y h => no_word_moves_any_raw_state W x y h⟩

end APFOne.StillWorld

namespace APFPaper6.MarkWorld

/-- The mark world meets the same typed forms of revision 2026-11-20.2, and in each context a
protocol that keeps a record moves a raw state. -/
theorem the_mark_world_meets_the_typed_forms_of_revision_2026_11_20_2_and_something_moves :
    EightHold each_distinction_respects ∧
    APFB02.B02SourceMeaning_r2 (Context := Fin 3) (X := fun _ => St)
      (Q := fun g => WordFrom Fr g) (P := fun g => {p : WordFrom Fr g // p ∈ protocols g})
      (Record := fun _ => Rc) InClass Delta maint suff uses ∧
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
      (fun _ _ => True) (fun _ => 1) ∧
    (∀ g : Fin 3, ∃ p : Pr g, (g, true) ∈ maint g p ∧ ∃ x y : St, Executes step p.val.2 x y ∧ y ≠ x) := by
  refine ⟨the_mark_world_meets_the_eight_declared_forms, the_mark_world_meets_B02_with_its_second_sentence,
    the_mark_world_meets_the_proposed_form_with_the_bill_said_of_processes, fun g => ?_⟩
  obtain ⟨p, hp, x, y, hex, f, hf, h0, h1⟩ := a_protocol_that_keeps_a_record_changes_what_is_recorded g
  refine ⟨p, hp, x, y, hex, fun e => ?_⟩
  rw [e] at h1
  rw [h1] at h0
  exact Bool.noConfusion h0

end APFPaper6.MarkWorld
