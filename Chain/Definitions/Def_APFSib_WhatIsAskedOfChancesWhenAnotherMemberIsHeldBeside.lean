/-
name: APFSib_WhatIsAskedOfChancesWhenAnotherMemberIsHeldBeside
title: What is asked of chances when another member is held beside
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, equal shares and equal chances, Closet b9420d2c0 and a0afe6743, 22 December 2026, on the author's words to him of 16:35, "So one sentence left to born?",
 and 16:45, "There is a proof for this - check math lit."; research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: definitions only.
statement: in words.
 FactsBeside: the conditions of `Facts` at every number of rings; sums of one over questions asked together; and a member's question has the same number when another member
 of the context is held beside it, on either side. A definition of what is asked, and no claim that anything has it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_RingsThatAllReadAlikeAndTheQuestionThatDoesNothing
import Definitions.Def_APFSib_TheStateThatAChangeMakes
import Definitions.Def_APFSib_AChangeAndThenAQuestionAsOneQuestionAndWhatIsAskedOfChancesThatAreFactsOfTheBills
import Theorems.Thm_APFSib_rings_that_all_read_alike_are_counted_by_one_branch_that_keeps_some_of_them_and_doing_nothing_returns_the_whole
import Theorems.Thm_APFSib_any_state_of_the_fragment_is_made_afresh_from_any_other_by_one_change_of_the_fragment
import Theorems.Thm_APFSib_the_share_of_a_question_after_a_change_is_the_share_of_the_change_and_the_question_run_together
import Theorems.Thm_APFSib_from_two_conditions_on_chances_one_of_bills_and_one_of_runs_questions_with_equal_shares_have_equal_chances_and_with_sums_of_one_the_chances_are_the_shares

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

/-- **What is asked of chances here,** for members of every number of rings: what was asked before; that over questions asked
together they sum to one; and that a member's question has the same chance with another member held beside it. -/
structure FactsBeside (chance : ∀ g : ℕ, Kept g → Question eps (T g) → ℝ) : Prop where
  facts : ∀ g, Facts eps heps (T g) (hT g) (chance g)
  together : ∀ g (F : Kept g) (M : Asked eps (T g)), ∑ o, chance g F (part eps heps (T g) (hT g) M o) = 1
  first : ∀ (m n : ℕ) (F : Kept m) (G : Kept n) (q : Question eps (T m)),
    chance (m * n) ⟨pairsKept F.1 G.1, (a_state_of_each_is_a_state_of_both F G).1⟩
      (questionOfBoth eps heps T hT q (whole eps T n fun F => (whole_share eps heps T hT n F).le)) = chance m F q
  second : ∀ (m n : ℕ) (F : Kept m) (G : Kept n) (q : Question eps (T n)),
    chance (m * n) ⟨pairsKept F.1 G.1, (a_state_of_each_is_a_state_of_both F G).1⟩
      (questionOfBoth eps heps T hT (whole eps T m fun F => (whole_share eps heps T hT m F).le) q) = chance n G q

end APFSib.ClosingOnTheOccupant
