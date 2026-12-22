/-
name: APFAuditor_WhatABranchsOwnEndsPayAsASumOfEntriesOfWholeBills
title: What a branch's own ends pay, as a sum of entries of whole bills
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 291, Closet 20514f860, auditor/291/check, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 paidTable: over the branch's ends, its runs and the preparations, the entries of the Auditor's message 284 added.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_OneEventAfterAnother
import Definitions.Def_APFAuditor_TheFullWordOfOneEntryFromTheSeatWhatItDrawsWhatItPaysAndTheTableOfAFamily
import Theorems.Thm_APFSib_K5_on_the_rebuilt_occupant_its_four_clauses_together_for_every_event_of_the_fragment_on_a_member_beside_a_reference_of_the_occupants_own_rings
import Theorems.Thm_APFAuditor_each_entry_of_K2s_comparison_is_one_full_run_from_the_seat_on_the_same_rings_and_the_ratio_of_the_two_sums_is_the_states_reading

set_option autoImplicit false

namespace APFAuditor.Account291

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K3OnTheOccupant

open scoped TensorProduct ComplexOrder Kronecker

open APFSib.K5OnTheOccupant APFAuditor.Fixed284

variable {n : ℕ} (e : NNReal) (T : Outs n → List (Hold n))

noncomputable def paidTable (P : List (Outs n)) (S : Branch n) : ℝ :=
  ((endsAfter S P).map fun q =>
    (S.map fun w => (P.map fun p => entry e T q w p).sum).sum).sum

end APFAuditor.Account291
