/-
name: APFSib_WhatIsAskedOfAtLeastAsLikelyOnGroupsOfAnswers
title: What is asked of at least as likely on groups of answers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, three packets on chance, Closet 81079bedc, 97ebe3d91 and d076520d4, 22 December 2026, on the author's words to him of 16:56, "I do read it that way",
 17:44, "we have that or can prove it - the answer that pays nothing", and 17:55, "derive that answers have chances"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 under: the answers of two askings that lie under a group of the first. LikelierOfRecords: conditions on an order of groups of answers. A definition of what is asked, and no claim that anything has it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_ATrialWithEveryRecordKeptWhatIsAskedAfterAnAnswerAndWhenLaterQuestionsAgreeAnswerByAnswer
import Definitions.Def_APFSib_OneAskingAfterAnotherAMemberHeldBesideAndWhatIsAskedOfChancesOfRecords
import Theorems.Thm_APFSib_with_every_record_an_answer_what_each_answer_leaves_is_one_vector_whose_size_is_its_share_and_trials_that_leave_the_same_vectors_agree_in_every_later_question
import Theorems.Thm_APFSib_a_number_for_each_answer_of_a_trial_with_every_record_kept_that_meets_six_conditions_is_the_answers_share_and_the_shares_meet_them

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {k j : ℕ} (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

/-- The answers of two askings together that fall under a group of the first's. -/
def under (A : Finset (Fin k)) : Finset (Fin (k * j)) := Finset.univ.filter fun z => (finProdFinEquiv.symm z).1 ∈ A

/-- **What is asked of "at least as likely".** It is said of two groups of a trial's answers. `whole`, `stays`, `beside`,
`names` and `nought` are as for chances. `total` and `trans`: any two groups can be compared, and so on down a line. `common`: what two
groups share makes no difference between them. `sure`: that no answer comes is not as likely as that some answer does. No numbers. -/
structure LikelierOfRecords (R : ∀ k g : ℕ, Prep g → Full eps (T g) k → Finset (Fin k) → Finset (Fin k) → Prop) : Prop where
  whole : ∀ k g P P' (M M' : Full eps (T g) k), NothingLaterTells eps (T g) M M' P P' → R k g P M = R k g P' M'
  stays : ∀ k j g P (M : Full eps (T g) k) (L : Later eps (T g) k j) A B, R k g P M A B ↔ R (k * j) g P (M.andThen eps heps (T g) (hT g) L) (under A) (under B)
  beside : ∀ k g m (P : Prep g) (Q : Prep m) (M : Full eps (T g) k), R k (g * m) (besideIt P Q) (M.alongside eps heps T hT m) = R k g P M
  names : ∀ k g P (M : Full eps (T g) k) (s : Equiv.Perm (Fin k)) A B, R k g P (M.named eps (T g) s) A B ↔ R k g P M (A.map s.toEmbedding) (B.map s.toEmbedding)
  nought : ∀ k g P (M : Full eps (T g) k) o, M.of eps (T g) P o = 0 → R k g P M ∅ {o} ∧ R k g P M {o} ∅
  total : ∀ k g P M A B, R k g P M A B ∨ R k g P M B A
  trans : ∀ k g P M A B C, R k g P M A B → R k g P M B C → R k g P M A C
  common : ∀ k g P M A B C, Disjoint A C → Disjoint B C → (R k g P M (A ∪ C) (B ∪ C) ↔ R k g P M A B)
  sure : ∀ k g P M, ¬R k g P M ∅ Finset.univ

end APFSib.ClosingOnTheOccupant
