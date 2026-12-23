/-
name: APFAuditor_TheReadingWithEveryOtherRingTurnedOverTheOutputOfAWordAndTheListedReadingOfAState
title: The reading with every other ring turned over, the output of a word, and the listed reading of a state
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (277), Closet branch auditor/277-e05447d4, 22 December 2026, on Sib 659 and MSG builder 610; research, carried under
 record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. opposed: the full reading with every ring but one turned over. output: a full reading after a word. reading: what the listed
    distinctions read at a state of the rebuilt context.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TheRebuiltOccupantItsListItsTasksItsRecordsItsSeatAndWhatItCarries
import Definitions.Def_APFSib_TheTableOfCompletedScoresItsTwoReadingsAndTheNumberOfAFamilyOfReadings
import Theorems.Thm_APFBuilder_the_rebuilt_occupant_meets_B06s_nine_sentences_holds_every_distinction_of_its_context_and_has_K1s_typed_form_on_its_own_records_at_a_whole_bill_of_two_n_k_epsilon
import Theorems.Thm_APFSib_from_a_table_that_meets_K1s_typed_hypotheses_the_score_adds_over_families_drawn_side_by_side_and_the_space_and_its_pairing_are_built_from_the_table_alone

set_option autoImplicit false

namespace APFAuditor.Table277

open APFPaper5.K1 APFSib.K1OnRecords APFSib.K1OnNRings APFOccupant.AnyRings

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFSib.K1Finish APFBuilder.K1OnHeldRings

open APFSib.MobiusOccupant.ContextHoldReach Matrix

variable {n : ℕ}

def opposed (r : Fin n) : Outs n := fun p => decide (p.1 ≠ r)

noncomputable def output (w : List (RMove n)) (o : Outs n) := ract w *ᵥ phases o

open APFPaper1.Continuation APFPaper1.Source APFB06 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.OccupantRebuilt APFSib.HeldRingWorld

variable (m : Made) (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

def reading (x : StM m n) : Outs n := fun i =>
  (tkM m eps C hC n i).1 (APFB01.physicalClass (CtM m eps C n) x)

open APFSib.K1FromTheTable APFSib.K1sTableOfOwnRecords APFSib.K1OnRecordsOfTallies

end APFAuditor.Table277
