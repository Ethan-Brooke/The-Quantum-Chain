/-
name: APFSib_from_two_conditions_on_chances_one_of_bills_and_one_of_runs_questions_with_equal_shares_have_equal_chances_and_with_sums_of_one_the_chances_are_the_shares
title: From two conditions on chances, one of bills and one of runs, questions with equal shares have equal chances, and with sums of one the chances are the shares
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, equal shares and equal chances, Closet b9420d2c0 and a0afe6743, 22 December 2026, on the author's words to him of 16:35, "So one sentence left to born?",
 and 16:45, "There is a proof for this - check math lit."; research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 For a member of n held rings, with a number for each state and each question, meeting the two conditions of `Facts`.
 1. the_same_runs: the family that a change's branch leaves, taken on by a question's branch, has the number of the two run together.
 2. equal_shares_are_equally_likely: on any state, questions with equal shares have equal numbers.
 3. chances_that_are_facts_are_the_shares: with sums of one over questions asked together as well, the numbers are the shares; and the shares meet all three.
note: Both conditions are hypotheses. The first, with sums of one, does not give the second: Auditor 292's Reset292 has numbers that meet the first and not the second. No input gives them, and no probability rule is derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_AChangeAndThenAQuestionAsOneQuestionAndWhatIsAskedOfChancesThatAreFactsOfTheBills
import Theorems.Thm_APFSib_any_state_of_the_fragment_is_made_afresh_from_any_other_by_one_change_of_the_fragment
import Theorems.Thm_APFSib_the_share_of_a_question_after_a_change_is_the_share_of_the_change_and_the_question_run_together
import Theorems.Thm_APFSib_the_closing_theorem_whole_the_six_items_the_measurements_asked_exactly_the_only_numbers_that_meet_the_four_conditions_and_how_often_in_shares
import Theorems.Thm_APFSib_on_any_state_numbers_that_sum_to_one_over_questions_asked_together_and_are_equal_where_the_shares_are_equal_are_the_shares_of_whole_bills
import Theorems.Thm_APFSib_a_branchs_ends_pay_nothing_or_at_least_one_whole_epsilon
import Definitions.Def_APFSib_TheStateThatAChangeMakes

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

/-- The same runs: the ends of the change, taken on by the question's branches, are the ends of the two run together. -/
theorem the_same_runs (S' S : Branch n) (P : List (Outs n)) : famNum (endsAfter (through S' S [[]]) P) = famNum (endsAfter S' (endsAfter S P)) := by
  rw [endsAfter_num, endsAfter_num, endsAfter_num, runNum_through, mulVec_mulVec]
  congr 1; simp [runNum, ract]

/-- **24. Equal shares, equal chances.** It is a theorem: it needs no sums and no swaps. -/
theorem equal_shares_are_equally_likely (chance : Kept n → Question eps T → ℝ) (h : Facts eps heps T hT chance) (F : Kept n)
    (q q' : Question eps T) (e : share eps T q.N q.L q.E F.1 = share eps T q'.N q'.L q'.E F.1) : chance F q = chance F q' := by
  obtain ⟨p, hp⟩ := made_afresh eps heps T hT F
  have alike : ∀ (G : Kept n) (r : Question eps T), share eps T r.N r.L r.E (changed eps heps T hT p G).1 = share eps T r.N r.L r.E F.1 := fun G r => by
    rw [(the_share_is_a_trace eps heps T hT r.N r.L r.hN r.hL r.E (changed eps heps T hT p G)).1, (the_share_is_a_trace eps heps T hT r.N r.L r.hN r.hL r.E F).1]
    rw [show rho (changed eps heps T hT p G).1 = rho F.1 from hp G]
  have go : ∀ r, chance F r = chance F (changeThenAsk eps heps T hT p r) := fun r =>
    (h.bills F (changed eps heps T hT p F) r r (fun x => (alike F x).symm) fun _ => rfl).trans (h.runs p F r)
  rw [go q, go q']
  refine h.bills F F _ _ (fun _ => rfl) fun G => ?_
  show share eps T (q.N * p.N) (q.L * p.L) (after q.E p.E) G.1 = share eps T (q'.N * p.N) (q'.L * p.L) (after q'.E p.E) G.1
  rw [share_after eps heps T hT, share_after eps heps T hT, alike, alike, e]

/-- **25. So the chances are the shares,** when over questions asked together they sum to one; on every state; and the shares are
such chances. -/
theorem chances_that_are_facts_are_the_shares (chance : Kept n → Question eps T → ℝ) :
    (Facts eps heps T hT chance ∧ ∀ F, ∀ M : Asked eps T, ∑ o, chance F (part eps heps T hT M o) = 1) ↔
      ∀ F q, chance F q = share eps T q.N q.L q.E F.1 := by
  constructor
  · rintro ⟨h, s⟩ F
    exact (equal_shares_equal_chances eps heps T hT F (chance F)).1 ⟨s F, fun q q' e => equal_shares_are_equally_likely eps heps T hT chance h F q q' e⟩
  · intro h
    refine ⟨⟨fun F F' q q' a b => by rw [h, h, b F, a q'], fun p F q => ?_⟩, fun F M => (Finset.sum_congr rfl fun o _ => h F _).trans (M.all F)⟩
    rw [h, h]; exact (share_after eps heps T hT p q F).symm

end APFSib.ClosingOnTheOccupant
