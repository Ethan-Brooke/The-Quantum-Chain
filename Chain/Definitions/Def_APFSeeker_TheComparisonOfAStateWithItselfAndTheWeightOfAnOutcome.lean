/-
name: APFSeeker_TheComparisonOfAStateWithItselfAndTheWeightOfAnOutcome
title: The comparison of a state with itself and the weight of an outcome
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 374 (Closet seeker/374), 23 December 2026, 15:05. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: closed, result. After a represented run.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_APreparationComparedWithItselfAfterEveryRun
import Theorems.Thm_APFSeeker_That_one_reader_is_the_ordered_reading_of_the_chain_the_readers_so_had_are_just_the_scores_of_K2_and_after_a_run_they_give_the_weights_of_the_named_outcomes
import Theorems.Thm_APFSeeker_Any_memory_from_which_the_fixed_questions_can_be_answered_tells_apart_all_the_raw_numbers_that_differ_and_what_is_had_against_itself_does_not

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw374

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370 APFSib.K2OneRun Astra.MergeReread Seeker.Link371 Seeker.Find372

open APFOne (gTwo cap)

open Seeker.Raw373

variable {n : ℕ} (δ : NNReal) (C : ℕ → NNReal) (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)

open APFSib.TheFarEndAtTheEnds

open scoped ComplexConjugate

def closed (s : OccSt n) := evaluate s.1 s.1

def result (w : List (RMove n)) (M : OccMs n) (k : Fin M.1) (s : OccSt n) : ℝ :=
  (occupantFragment n).weight ((occupantProcesses n).act w s)
    ((occupantFragment n).effectOf M k)

include hC hd

end Seeker.Raw374
