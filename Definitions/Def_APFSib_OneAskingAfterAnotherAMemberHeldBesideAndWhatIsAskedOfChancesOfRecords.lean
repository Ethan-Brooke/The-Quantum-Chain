/-
name: APFSib_OneAskingAfterAnotherAMemberHeldBesideAndWhatIsAskedOfChancesOfRecords
title: One asking after another, a member held beside, and what is asked of chances of records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, three packets on chance, Closet 81079bedc, 97ebe3d91 and d076520d4, 22 December 2026, on the author's words to him of 16:56, "I do read it that way",
 17:44, "we have that or can prove it - the answer that pays nothing", and 17:55, "derive that answers have chances"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Full.andThen: an asking, and then another; the two answers together are one answer. Full.alongside: the asking with a second member held beside, unasked.
 ChancesOfRecords: six conditions on a number for each answer. whole: trials that agree in all later shares have it alike. stays: what is asked afterwards does not alter it.
 beside: nor does another member. names: names are only names. nought: an answer of share nought has nought. one: they sum to one.
 A definition of what is asked, and no claim that anything has it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_ATrialWithEveryRecordKeptWhatIsAskedAfterAnAnswerAndWhenLaterQuestionsAgreeAnswerByAnswer
import Definitions.Def_APFSib_WhatIsAskedOfChancesWhenAnotherMemberIsHeldBeside
import Definitions.Def_APFSib_RingsThatAllReadAlikeAndTheQuestionThatDoesNothing
import Theorems.Thm_APFSib_with_every_record_an_answer_what_each_answer_leaves_is_one_vector_whose_size_is_its_share_and_trials_that_leave_the_same_vectors_agree_in_every_later_question
import Theorems.Thm_APFSib_with_a_further_condition_on_a_member_held_beside_the_chances_are_the_shares_by_counting_rings_with_each_question_that_is_summed_of_one_branch
import Theorems.Thm_APFSib_rings_that_all_read_alike_are_counted_by_one_branch_that_keeps_some_of_them_and_doing_nothing_returns_the_whole
import Theorems.Thm_APFSib_a_turn_with_rational_entries_carries_one_vector_to_another_of_its_length_and_leaves_a_vector_they_meet_alike_and_each_such_turn_is_one_change_with_one_branch

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {n k j : ℕ}

section one_member

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

/-- An asking, and then another: the two answers together are one answer. -/
def Full.andThen (M : Full eps T k) (R : Later eps T k j) : Full eps T (k * j) where
  L := R.L * M.L
  S z := through (R.S (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2) (M.S (finProdFinEquiv.symm z).1) [[]]
  hL := Nat.mul_pos R.hL M.hL
  all := by
    rw [all_iff eps heps T hT _ (Nat.mul_pos R.hL M.hL)]
    have m := (all_iff eps heps T hT M.L M.hL M.S).1 M.all
    have r := fun o => (all_iff eps heps T hT R.L R.hL (R.S o)).1 (R.all o)
    simp only [does_through]
    rw [Equiv.sum_comp finProdFinEquiv.symm fun p : Fin k × Fin j => (does R.L (R.S p.1 p.2) * does M.L (M.S p.1))ᴴ * (does R.L (R.S p.1 p.2) * does M.L (M.S p.1)),
      Fintype.sum_prod_type, ← m]
    refine Finset.sum_congr rfl fun o _ => ?_
    have : ∀ x, (does R.L (R.S o x) * does M.L (M.S o))ᴴ * (does R.L (R.S o x) * does M.L (M.S o)) = (does M.L (M.S o))ᴴ * ((does R.L (R.S o x))ᴴ * does R.L (R.S o x)) * does M.L (M.S o) := fun x => by
      rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    simp only [this]
    rw [← Finset.sum_mul, ← Finset.mul_sum, r, mul_one]

end one_member

section two_members

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

/-- The first member is asked, and the second is held beside it, unasked. -/
def Full.alongside (m : ℕ) (M : Full eps (T n) k) : Full eps (T (n * m)) k where
  L := M.L * 1
  S o := branchOfBoth (M.S o) [[]]
  hL := Nat.mul_pos M.hL one_pos
  all := by
    rw [all_iff eps heps (T (n * m)) (hT _) _ (Nat.mul_pos M.hL one_pos)]
    have h := (all_iff eps heps (T n) (hT n) M.L M.hL M.S).1 M.all
    have one : ∀ o, does (M.L * 1) (branchOfBoth (n := m) (M.S o) [[]]) = inFirst m (does M.L (M.S o)) := fun o => by
      rw [does, does, branchOfBoth_num, both, map_smul, mul_one, show runNum ([[]] : Branch m) = 1 by simp [runNum, ract], map_one, mul_one]
    simp only [one, ← star_eq_conjTranspose, ← map_star, ← map_mul]
    rw [← map_sum]; simp only [star_eq_conjTranspose]; rw [h, map_one]

/-- **What is asked of chances.** A chance is given to each answer of a trial, with every record kept.
`whole`: B01. Two trials that nothing later tells apart have their chances alike. `stays`: an answer that has come has come, and what is
asked after it does not alter how likely it was. `beside`: nor does another member, held beside and unasked. `names`: names are only
names. `nought`: an answer is a record, and one that pays nothing does not come. `one`: one answer comes. -/
structure ChancesOfRecords (chance : ∀ k g : ℕ, Prep g → Full eps (T g) k → Fin k → ℝ) : Prop where
  whole : ∀ k g P P' (M M' : Full eps (T g) k), NothingLaterTells eps (T g) M M' P P' → chance k g P M = chance k g P' M'
  stays : ∀ k j g P (M : Full eps (T g) k) (R : Later eps (T g) k j) o, chance k g P M o = ∑ x, chance (k * j) g P (M.andThen eps heps (T g) (hT g) R) (finProdFinEquiv (o, x))
  beside : ∀ k g m (P : Prep g) (Q : Prep m) (M : Full eps (T g) k), chance k (g * m) (besideIt P Q) (M.alongside eps heps T hT m) = chance k g P M
  names : ∀ k g P (M : Full eps (T g) k) (s : Equiv.Perm (Fin k)) o, chance k g P (M.named eps (T g) s) o = chance k g P M (s o)
  nought : ∀ k g P (M : Full eps (T g) k) o, M.of eps (T g) P o = 0 → chance k g P M o = 0
  one : ∀ k g P (M : Full eps (T g) k), ∑ o, chance k g P M o = 1

end two_members

end APFSib.ClosingOnTheOccupant
