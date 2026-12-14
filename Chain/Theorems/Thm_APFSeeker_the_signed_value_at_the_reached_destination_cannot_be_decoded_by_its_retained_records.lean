/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 135
name: APFSeeker_the_signed_value_at_the_reached_destination_cannot_be_decoded_by_its_retained_records
title: The reached original destination separates a signed amplitude from a retained numerical record
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 135. Original B06 grid and retained marks, Seeker 105 and 134, Paper 24 Supplement v1.5 and Paper 1 whole-word continuation.
statement: Two reachable cuts with different signed values agree throughout all native retained-data tests, with the same complete-prefix budgets for every future word.
-/
import Theorems.Thm_APFSeeker_one_original_destination_reaches_a_different_signed_reading_with_the_same_book_marks_and_whole_bill
import Theorems.Thm_APFSeeker_even_the_full_original_listed_read_and_paid_attempt_tree_cannot_tell_a_common_field_phase

set_option autoImplicit false
open APFPaper1.Continuation APFOne APFOne.FieldContinuation
open Seeker.Destination135 (base mate baseWord mateWord launch)
open Seeker.Field134 (port)
namespace Seeker.SignedRead135

theorem noCommonRead {j : Ctx} (u : Word Fr gTwo j)
    (decode : ((APFPaper6.TiedGrid.Rc → Bool) × APFMark.Words.St j.2) → ℤ × ℤ) :
    ¬ ∃ v w, Executes step u base v ∧ Executes step u mate w ∧
      decode (v.1.1,v.2) = port base.1.2 ∧ decode (w.1.1,w.2) = port mate.1.2 := by
  exact RecordPhase135.noSignedRecord (0,1) u base
    (by rw [Destination135.values.1,Destination135.values.2]; decide) decode

theorem noAdaptiveRead :
    ¬ ∃ policy : Tree (ℤ × ℤ) gTwo,
      answer policy base = port base.1.2 ∧ answer policy mate = port mate.1.2 := by
  exact RecordPhase135.noPolicyReading (0,1) (by decide) base
    (by rw [Destination135.values.1,Destination135.values.2]; decide)

theorem sameCompleteAdmissions (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {j : Ctx} (u : Word Fr gTwo j) :
    InClass C gTwo launch ⟨j,baseWord.append u⟩ ↔
      InClass C gTwo launch ⟨j,mateWord.append u⟩ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,baseFuture,mateFuture⟩ :=
    Destination135.twoCuts C hc hr
  rw [baseFuture u,mateFuture u]
  apply and_congr_left
  intro _
  exact (CornerScalar.word (0,1) (by decide) u base).symm

end Seeker.SignedRead135
