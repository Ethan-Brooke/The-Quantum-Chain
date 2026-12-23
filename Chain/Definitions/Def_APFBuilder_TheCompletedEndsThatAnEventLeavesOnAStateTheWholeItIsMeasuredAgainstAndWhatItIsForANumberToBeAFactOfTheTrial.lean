/-
name: APFBuilder_TheCompletedEndsThatAnEventLeavesOnAStateTheWholeItIsMeasuredAgainstAndWhatItIsForANumberToBeAFactOfTheTrial
title: The completed ends that an event leaves on a state, the whole it is measured against, and what it is for a number to be a fact of the trial
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 22 December 2026 (builder/627 in the Closet), on the next test that Auditor 292 recommends; research under record 196.
status: definitions only.
statement: in words.
 completed, trial: the ends of the completed runs, each with its test, a list for each family and each branch, kept apart. whole: what a question's branches of runs that do
 nothing pay on a state. OfTheTrial: numbers given to states and questions are alike where the completed ends are the same, up to order, and the whole is the same amount.
 A definition of what is asked, and no claim that anything has it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_AChangeAndThenAQuestionAsOneQuestionAndWhatIsAskedOfChancesThatAreFactsOfTheBills
import Theorems.Thm_APFSib_from_two_conditions_on_chances_one_of_bills_and_one_of_runs_questions_with_equal_shares_have_equal_chances_and_with_sums_of_one_the_chances_are_the_shares
import Theorems.Thm_APFAuditor_a_condition_of_bills_with_sums_of_one_does_not_give_that_changing_and_then_asking_has_the_chance_of_the_two_run_together
import Theorems.Thm_APFSib_each_score_of_a_test_with_a_preparation_is_the_bill_of_one_completed_run_on_the_occupants_own_context_less_half_of_the_whole_bill

set_option autoImplicit false

namespace APFBuilder.OneTrial

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant APFSib.ClosingOnTheOccupant

variable {n : ℕ}

/-- What one branch leaves on one family of preparations when every run is taken to its test: the ends of the completed runs. -/
def completed (T : Outs n → List (Hold n)) (S : Branch n) (P : List (Outs n)) : List (Outs n) := endsOf T (endsAfter S P) S P

/-- What an event leaves on a state: the completed ends, a list for each family and each branch, kept apart. -/
def trial (T : Outs n → List (Hold n)) (E : Event n) (F : List (List (Outs n))) : List (List (Outs n)) :=
  F.flatMap fun P => E.map fun S => completed T S P

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

/-- The whole that a question is measured against, on a state: what its branches of runs that do nothing pay. -/
noncomputable def whole (q : Question eps T) (F : Kept n) : ℝ := q.N * paid eps T (reference n q.L) F.1

/-- **What is asked here in place of `Facts.runs`:** the number given to a state and a question is a fact of the trial as it is
run. Where the completed ends are the same, list for list, and the whole they are measured against is the same, so is the number. -/
def OfTheTrial (chance : Kept n → Question eps T → ℝ) : Prop :=
  ∀ F F' q q', (trial T q.E F.1).Perm (trial T q'.E F'.1) → whole eps T q F = whole eps T q' F' → chance F q = chance F' q'

end APFBuilder.OneTrial
