/-
name: APFAuditor_a_condition_of_bills_with_sums_of_one_does_not_give_that_changing_and_then_asking_has_the_chance_of_the_two_run_together
title: A condition of bills with sums of one does not give that changing and then asking has the chance of the two run together
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 292, checks on the closing theorem and on equal shares, Closet 994fea0da, auditor/292/check, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 For two rings.
 1. reset: a change that makes one state afresh, said of the shares of what is asked after it.
 2. afterCut: two changes, each with the share one on every state, after which one and the same question has the share one, and nought.
 3. independent: numbers, nought or more, that sum to one over questions asked together and meet the condition of bills in full, and give one to a question asked after a change and
    nought to the two run together.
note: A test of logical independence, and no candidate for physics (Auditor 292). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFAuditor_AChangeReadAsAQuestion
import Theorems.Thm_APFAuditor_on_two_axes_pooled_a_question_of_share_one_half_may_have_the_number_one_or_nought_under_the_four_conditions_of_chances
import Theorems.Thm_APFSib_any_state_of_the_fragment_is_made_afresh_from_any_other_by_one_change_of_the_fragment
import Theorems.Thm_APFSib_the_share_of_a_question_after_a_change_is_the_share_of_the_change_and_the_question_run_together
import Theorems.Thm_APFSib_from_two_conditions_on_chances_one_of_bills_and_one_of_runs_questions_with_equal_shares_have_equal_chances_and_with_sums_of_one_the_chances_are_the_shares
import Definitions.Def_APFSib_TheStateThatAChangeMakes
import Definitions.Def_APFSib_AChangeAndThenAQuestionAsOneQuestionAndWhatIsAskedOfChancesThatAreFactsOfTheBills

set_option autoImplicit false

namespace APFAuditor.Reset292

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

open APFSib.ClosingOnTheOccupant APFAuditor.Mix292

variable (eps : ℝ) (heps : 0 < eps) (T : Outs 2 → List (Hold 2)) (hT : ∀ o, Tests (T o) o)

include heps hT in
theorem reset (F : Kept 2) :
    ∃ p : Change eps T, ∀ G q, ans eps T G (changeThenAsk eps heps T hT p q) = ans eps T F q := by
  obtain ⟨p,hp⟩ := made_afresh eps heps T hT F
  refine ⟨p,fun G q => ?_⟩
  change share eps T (q.N * p.N) (q.L * p.L) (after q.E p.E) G.1 = share eps T q.N q.L q.E F.1
  rw [share_after eps heps T hT,
      (the_share_is_a_trace eps heps T hT _ _ q.hN q.hL _ (changed eps heps T hT p G)).1,
      (the_share_is_a_trace eps heps T hT _ _ q.hN q.hL _ F).1,
      show rho (changed eps heps T hT p G).1 = rho F.1 from hp G]

/-- Equality on all states as terminal tests does not identify the processes with a next question. -/
theorem afterCut :
    ∃ (u v : Change eps T) (q : Question eps T), ∀ F : Kept 2,
      ans eps T F (test eps T u) = 1 ∧ ans eps T F (test eps T v) = 1 ∧
      ans eps T F (changeThenAsk eps heps T hT u q) = 1 ∧
      ans eps T F (changeThenAsk eps heps T hT v q) = 0 := by
  obtain ⟨_,q,_,_,_,_,_,_,_,P,Q,_,hp,hq,_⟩ := APFAuditor.Pair292.witness eps heps T hT
  obtain ⟨u,hu⟩ := reset eps heps T hT (alone P)
  obtain ⟨v,hv⟩ := reset eps heps T hT (alone Q)
  exact ⟨u,v,q,fun F => ⟨u.all F,v.all F,(hu F q).trans hp,(hv F q).trans hq⟩⟩

/-- Even with full descent as in Facts.bills, normalization and nonnegativity,
    changing then asking still needs an identification of chance across the two protocols. -/
theorem independent :
    ∃ c : Kept 2 → Question eps T → ℝ,
      (∀ F q, 0 ≤ c F q) ∧
      (∀ F (M : Asked eps T), ∑ o, c F (part eps heps T hT M o) = 1) ∧
      (∀ F F' q q', (∀ r, ans eps T F r = ans eps T F' r) →
        (∀ G, ans eps T G q = ans eps T G q') → c F q = c F' q') ∧
      (∃ p F q, c (changed eps heps T hT p F) q = 1 ∧
        c F (changeThenAsk eps heps T hT p q) = 0) := by
  obtain ⟨_,q,_,_,_,_,_,_,_,P,Q,_,hp,hq,_⟩ := APFAuditor.Pair292.witness eps heps T hT
  obtain ⟨v,hv⟩ := reset eps heps T hT (alone Q)
  have a := the_shares_are_chances eps heps T hT (alone P)
  exact ⟨fun _ => ans eps T (alone P),fun _ => a.nonneg,fun _ => a.together,
    fun _ _ _ _ _ h => h (alone P),v,alone P,q,hp,(hv (alone P) q).trans hq⟩

end APFAuditor.Reset292
