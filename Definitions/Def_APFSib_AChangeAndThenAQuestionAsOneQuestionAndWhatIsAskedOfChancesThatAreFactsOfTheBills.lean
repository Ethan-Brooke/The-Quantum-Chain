/-
name: APFSib_AChangeAndThenAQuestionAsOneQuestionAndWhatIsAskedOfChancesThatAreFactsOfTheBills
title: A change and then a question as one question, and what is asked of chances that are facts of the bills
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, equal shares and equal chances, Closet b9420d2c0 and a0afe6743, 22 December 2026, on the author's words to him of 16:35, "So one sentence left to born?",
 and 16:45, "There is a proof for this - check math lit."; research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: definitions only.
statement: in words.
 changeThenAsk: the change and the asking run together, a question. Facts: two conditions on numbers given to states and questions. bills: states that no question's bills
 tell apart have the same numbers, and so do questions that no state's bills tell apart. runs: to change a state and then ask has the number of the two run together.
 A definition of what is asked, and no claim that anything has it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_TheStateThatAChangeMakes
import Theorems.Thm_APFSib_any_state_of_the_fragment_is_made_afresh_from_any_other_by_one_change_of_the_fragment
import Theorems.Thm_APFSib_the_share_of_a_question_after_a_change_is_the_share_of_the_change_and_the_question_run_together
import Theorems.Thm_APFSib_the_closing_theorem_whole_the_six_items_the_measurements_asked_exactly_the_only_numbers_that_meet_the_four_conditions_and_how_often_in_shares
import Theorems.Thm_APFSib_on_any_state_numbers_that_sum_to_one_over_questions_asked_together_and_are_equal_where_the_shares_are_equal_are_the_shares_of_whole_bills
import Theorems.Thm_APFSib_a_branchs_ends_pay_nothing_or_at_least_one_whole_epsilon

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

/-- The change and the asking, run together: one question. -/
def changeThenAsk (p : Change eps T) (q : Question eps T) : Question eps T :=
  ⟨q.N * p.N, q.L * p.L, after q.E p.E, Nat.mul_pos q.hN p.hN, Nat.mul_pos q.hL p.hL, fun F => (share_after eps heps T hT p q F).trans_le (q.most _)⟩

/-- **What is asked of chances here,** given as a number to each state and each question.
`bills`: states that no question's bills tell apart, and questions that no state's bills tell apart, have one chance between them.
`runs`: to change a state and then ask is to ask the change and the question run together. -/
structure Facts (chance : Kept n → Question eps T → ℝ) : Prop where
  bills : ∀ F F' q q', (∀ r : Question eps T, share eps T r.N r.L r.E F.1 = share eps T r.N r.L r.E F'.1) →
    (∀ G : Kept n, share eps T q.N q.L q.E G.1 = share eps T q'.N q'.L q'.E G.1) → chance F q = chance F' q'
  runs : ∀ p F q, chance (changed eps heps T hT p F) q = chance F (changeThenAsk eps heps T hT p q)

end APFSib.ClosingOnTheOccupant
