/-
name: APFSib_OneEventAfterAnother
title: One event after another
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K5 on the rebuilt occupant, Closet 092e29669, 22 December 2026, on the author's word to him of 14:51, "Yes, let's close K5 next.";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 after: each branch of the later event run on each branch of the earlier, with both records kept.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFSib_BranchesOfMergedRunsEventsOfBranchesKeptApartTheirMapsAndWhatTheyReturnInWholeBills
import Theorems.Thm_APFSib_every_event_made_of_merged_closed_runs_of_a_member_is_positive_beside_every_reference_and_what_it_returns_in_whole_bills_is_the_trace_of_what_it_makes

set_option autoImplicit false

namespace APFSib.K5OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K3OnTheOccupant

open scoped TensorProduct ComplexOrder Kronecker

variable {k n : ℕ}

/-- One event after another: each branch of the later run on each branch of the earlier, both records kept. -/
def after (E' E : Event n) : Event n := E'.flatMap fun S' => E.map fun S => through S' S [[]]

end APFSib.K5OnTheOccupant
