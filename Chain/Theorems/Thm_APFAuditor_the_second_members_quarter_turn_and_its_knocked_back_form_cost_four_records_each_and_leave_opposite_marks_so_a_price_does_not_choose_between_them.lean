/-
name: APFAuditor_the_second_members_quarter_turn_and_its_knocked_back_form_cost_four_records_each_and_leave_opposite_marks_so_a_price_does_not_choose_between_them
title: The second member's quarter turn and its knocked back form cost four records each and leave opposite marks, so a price does not choose between them
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 290, Closet 8be95ca07, auditor/290/check, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 In a context of two times two held rings, from the seat.
 1. contrast: the second member's quarter turn, done as two knocks, is one knock of every ring. It leaves four marked outputs. The same run with each
    knock done as a knock back leaves four, and they are just the other four.
 2. paidContrast: each is one whole paid run, at four eps.
note: The Auditor: so the price and ring 0 alone do not say which way round the second member turns. That is clause 27. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFAuditor_TheSecondMembersQuarterTurnAsTwoKnocksAndTheSameKnockedBack
import Theorems.Thm_APFAuditor_the_old_family_and_both_orders_of_two_members_runs_on_it_are_whole_paid_experiments_and_each_member_acts_by_one_run_at_every_index_of_the_other
import Definitions.Def_APFAuditor_AMembersRunPutAtTheContextsWidthTheLaunchOfAFamilyAndAWholePaidRunFromTheSeat

set_option autoImplicit false

namespace APFAuditor.Mirror290

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

open scoped Kronecker ComplexOrder

open APFSib.K4OnTheOccupant

variable {m n g : ℕ}

theorem contrast :
    readF = (everyRing (2*2)).act (fun _ => true) ∧
    (marked readF).card = 4 ∧ (marked readB).card = 4 ∧
    ∀ x, (x ∈ marked readF ↔ x ∉ marked readB) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext ⟨i,b⟩
    fin_cases i <;> cases b <;> rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem paidContrast (M : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g) :
    Family290.paidRun M e C forward (marked readF) ∧
    Family290.paidRun M e C reverseTurn (marked readB) ∧
    (marked readF).card = 4 ∧ (marked readB).card = 4 ∧
    ∀ x, (x ∈ marked readF ↔ x ∉ marked readB) :=
  ⟨Family290.run M e C hC _ _ rfl, Family290.run M e C hC _ _ rfl, contrast.2⟩

end APFAuditor.Mirror290
