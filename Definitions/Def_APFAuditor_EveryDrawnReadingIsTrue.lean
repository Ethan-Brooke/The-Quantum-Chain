/-
name: APFAuditor_EveryDrawnReadingIsTrue
title: Every drawn reading is true
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 296, on Sib 665 and builder 631 and 632, Closet 80f74fdf8, auditor/296/check294, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems. No statement is changed.
status: definitions only.
statement: in words.
 live: each output on the book reads true.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheRebuiltOccupantItsListItsTasksItsRecordsItsSeatAndWhatItCarries
import Theorems.Thm_APFBuilder_the_rebuilt_occupant_meets_B06s_nine_sentences_holds_every_distinction_of_its_context_and_has_K1s_typed_form_on_its_own_records_at_a_whole_bill_of_two_n_k_epsilon

set_option autoImplicit false

namespace APFAuditor.Finish296

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (cap : ∀ g, e * (2 * g : ℕ) ≤ C g)

def live {g : ℕ} (s : StM m g) : Prop :=
  ∀ r ∈ s.2, readAgainst (m.outs g s.1) r = true

end APFAuditor.Finish296
