/-
name: APFAuditor_MassTimesChanceOfAListOfFamilies
title: Mass times chance of a list of families
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 292, checks on the closing theorem and on equal shares, Closet 994fea0da, auditor/292/check, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 total: mass times the number given, for a list with a live family; nought for a list with none.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFAuditor_TwoStatesPooledTheirMassesAndTheShareAsAnAnswer
import Theorems.Thm_APFAuditor_a_question_certain_on_a_pool_of_families_is_certain_on_each_part_so_the_four_conditions_of_chances_do_not_fix_the_numbers_on_a_pool

set_option autoImplicit false

namespace APFAuditor.Link292

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

open APFSib.ClosingOnTheOccupant APFAuditor.Mix292

variable {n : ℕ} (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

variable (c : Kept n → Question eps T → ℝ)

/-- A possible interpretation to test, with zero assigned to a list of zero mass. -/
noncomputable def total (A : List (List (Outs n))) (q : Question eps T) : ℝ := by
  classical
  exact if h : ∃ P ∈ A, famNum P ≠ 0 then mass (⟨A,h⟩ : Kept n) * c ⟨A,h⟩ q else 0

end APFAuditor.Link292
