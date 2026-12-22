/-
name: APFAuditor_TheNewestRunOfEachContextOfALineAndItsScoreReadOffItsBill
title: The newest run of each context of a line, and its score read off its bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 288, Closet 77380bd96, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. newest: at stage k, the run from the seat by way of the first loop to the k-th.
 2. paidScore: its bill, less half of the whole bill, over the copies, the reference and epsilon.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFAuditor_the_linked_runs_bill_less_half_the_whole_bill_over_its_copies_and_its_reference_is_the_newer_loops_table_entry

set_option autoImplicit false

namespace APFAuditor.Trial288

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun APFSib.K3OnTheOccupant Filter

open APFSib.OneContextMadeFiner

variable {n : ℕ} (T : Outs n → List (Hold n)) (hT : ∀ q, Tests (T q) q)
    (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

noncomputable def newest (S : ℕ → List (List (RMove n))) (o p : Outs n) (k : ℕ) :
    WordFrom Fr (rings n (size S k)) :=
  ⟨_, testWord (route S T o p (Nat.zero_le k) (Nat.le_refl k)) (kept_at S T o p k k)⟩

noncomputable def paidScore (S : ℕ → List (List (RMove n))) (L : ℕ → ℕ) (o p : Outs n) (k : ℕ) : ℝ :=
  let g := rings n (size S k)
  ((calibration e g (resource g (newest T S o p k)) : ℝ) -
    (calibration e g (resource g (whole g).val) : ℝ)/2) / ((times' S k k : ℝ) * ((e : ℝ) * L k))

end APFAuditor.Trial288
