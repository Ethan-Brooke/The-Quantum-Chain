/-
name: APFAuditor_TheLaterWordFromTheFirstCut
title: The later word from the first cut
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 296, on Sib 665 and builder 631 and 632, Closet 80f74fdf8, auditor/296/check294, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems. No statement is changed.
status: definitions only.
statement: in words.
 later: from the state after the first writing, write a second answer and read the pair.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_TwoAnswersWrittenOnTwoRingsAndTheWordThatReadsAPairOfThem
import Theorems.Thm_APFAuditor_on_the_rebuilt_occupant_one_launch_writes_two_answers_keeps_both_and_reads_the_pair_on_one_paid_run_and_the_whole_drawing_with_them_is_four_epsilon

set_option autoImplicit false

namespace APFAuditor.Register296

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (cap : ∀ g, e * (2 * g : ℕ) ≤ C g)

/-- Before the second writing, either offer is possible. The composite
recognizes the first mark. A future choice need not already be held. -/
def later (a b : Bool) (back : Hold 3) : Word Fr 2 2 :=
  .cons (.draw (keyB b)) (readTwo a b back (.nil 2))

end APFAuditor.Register296
