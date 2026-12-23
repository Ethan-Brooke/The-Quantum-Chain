/-
name: APFAuditor_TheFullWordOfOneEntryFromTheSeatWhatItDrawsWhatItPaysAndTheTableOfAFamily
title: The full word of one entry from the seat, what it draws, what it pays, and the table of a family
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 284, Closet auditor branch commit a9cab23da, 22 December 2026, in answer to Sib 661 and MSG builder 618; research, carried under record 196.
status: definitions only.
statement: in words.
 1. moves, selected: prepare p, do w, turn to q; and what then reads marked.
 2. entry, table: the bill of that one run less half of the whole bill; and the sum of the entries over a family.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TheBillOfOneCompletedRunFromOneReadingThroughARunToTheTestOfAnother
import Definitions.Def_APFSib_ManyReadingsHeldSideBySideOnRingsOfTheirOwnAndTheOneRunThatDoesThemAll
import Theorems.Thm_APFBuilder_K2_on_the_rebuilt_occupant_with_effects_read_of_one_run_at_a_time_so_what_is_returned_is_of_the_classes_and_made_of_completed_bills
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_every_merged_score_is_one_run_with_one_bill_when_the_members_are_held_side_by_side_on_rings_of_their_own

set_option autoImplicit false

namespace APFAuditor.Fixed284

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose

variable {n : ℕ} (m : Made) (e : NNReal) (C : ℕ → NNReal)
  (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)
  (T : Outs n → List (Hold n)) (hT : ∀ q, Tests (T q) q)

def moves (q : Outs n) (w : List (RMove n)) (p : Outs n) :=
  fromSeat p :: (holdsOf w ++ T q)

def selected (q : Outs n) (w : List (RMove n)) (p : Outs n) :=
  marked (doneTo (moves T q w p) fun _ => true)

noncomputable def entry (q : Outs n) (w : List (RMove n)) (p : Outs n) : ℝ :=
  (calibration e n (resource n ⟨n,testWord (moves T q w p) (selected T q w p)⟩) : ℝ) -
     (calibration e n (resource n (whole n).val) : ℝ) / 2

noncomputable def table (P : List (Outs n)) (S : List (List (RMove n))) :=
  (P.map fun q => (S.map fun w => (P.map fun p => entry e T q w p).sum).sum).sum

end APFAuditor.Fixed284
