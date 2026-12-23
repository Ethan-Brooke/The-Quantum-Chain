/-
name: APFSib_WhatIsAskedOfChancesAndOfLikelierWithNoRunInPlaceOfNought
title: What is asked of chances and of likelier with no run in place of nought
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, three packets on chance, Closet 81079bedc, 97ebe3d91 and d076520d4, 22 December 2026, on the author's words to him of 16:56, "I do read it that way",
 17:44, "we have that or can prove it - the answer that pays nothing", and 17:55, "derive that answers have chances"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 ChancesOfRuns, LikelierOfRuns: the conditions as before, with this in place of the one on share nought: an answer whose branch has no run has nought.
 A definition of what is asked, and no claim that anything has it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_WhatIsAskedOfAtLeastAsLikelyOnGroupsOfAnswers
import Theorems.Thm_APFSib_no_rule_that_respects_later_shares_and_names_settles_which_answer_comes_and_an_order_of_likelier_that_meets_the_conditions_is_the_order_of_the_shares

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {k j : ℕ} (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

/-- **What is asked of chances, with nought taken out.** As before: `whole`, B01; `stays` and `beside`, an answer that has come has come;
`names`; and `one`, that one answer comes. In place of the clause on nought there is only `noRun`: an answer to which no run leads does
not come. -/
structure ChancesOfRuns (chance : ∀ k g : ℕ, Prep g → Full eps (T g) k → Fin k → ℝ) : Prop where
  whole : ∀ k g P P' (M M' : Full eps (T g) k), NothingLaterTells eps (T g) M M' P P' → chance k g P M = chance k g P' M'
  stays : ∀ k j g P (M : Full eps (T g) k) (R : Later eps (T g) k j) o, chance k g P M o = ∑ x, chance (k * j) g P (M.andThen eps heps (T g) (hT g) R) (finProdFinEquiv (o, x))
  beside : ∀ k g m (P : Prep g) (Q : Prep m) (M : Full eps (T g) k), chance k (g * m) (besideIt P Q) (M.alongside eps heps T hT m) = chance k g P M
  names : ∀ k g P (M : Full eps (T g) k) (s : Equiv.Perm (Fin k)) o, chance k g P (M.named eps (T g) s) o = chance k g P M (s o)
  noRun : ∀ k g P (M : Full eps (T g) k) o, M.S o = [] → chance k g P M o = 0
  one : ∀ k g P (M : Full eps (T g) k), ∑ o, chance k g P M o = 1

/-- **What is asked of "at least as likely", with nought taken out.** An answer to which no run leads is as good as none. -/
structure LikelierOfRuns (R : ∀ k g : ℕ, Prep g → Full eps (T g) k → Finset (Fin k) → Finset (Fin k) → Prop) : Prop where
  whole : ∀ k g P P' (M M' : Full eps (T g) k), NothingLaterTells eps (T g) M M' P P' → R k g P M = R k g P' M'
  stays : ∀ k j g P (M : Full eps (T g) k) (L : Later eps (T g) k j) A B, R k g P M A B ↔ R (k * j) g P (M.andThen eps heps (T g) (hT g) L) (under A) (under B)
  beside : ∀ k g m (P : Prep g) (Q : Prep m) (M : Full eps (T g) k), R k (g * m) (besideIt P Q) (M.alongside eps heps T hT m) = R k g P M
  names : ∀ k g P (M : Full eps (T g) k) (s : Equiv.Perm (Fin k)) A B, R k g P (M.named eps (T g) s) A B ↔ R k g P M (A.map s.toEmbedding) (B.map s.toEmbedding)
  noRun : ∀ k g P (M : Full eps (T g) k) o, M.S o = [] → R k g P M ∅ {o} ∧ R k g P M {o} ∅
  total : ∀ k g P M A B, R k g P M A B ∨ R k g P M B A
  trans : ∀ k g P M A B C, R k g P M A B → R k g P M B C → R k g P M A C
  common : ∀ k g P M A B C, Disjoint A C → Disjoint B C → (R k g P M (A ∪ C) (B ∪ C) ↔ R k g P M A B)
  sure : ∀ k g P M, ¬R k g P M ∅ Finset.univ

end APFSib.ClosingOnTheOccupant
