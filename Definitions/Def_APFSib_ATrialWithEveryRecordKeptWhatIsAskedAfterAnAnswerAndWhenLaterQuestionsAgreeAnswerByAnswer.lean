/-
name: APFSib_ATrialWithEveryRecordKeptWhatIsAskedAfterAnAnswerAndWhenLaterQuestionsAgreeAnswerByAnswer
title: A trial with every record kept, what is asked after an answer, and when later questions agree answer by answer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, three packets on chance, Closet 81079bedc, 97ebe3d91 and d076520d4, 22 December 2026, on the author's words to him of 16:56, "I do read it that way",
 17:44, "we have that or can prove it - the answer that pays nothing", and 17:55, "derive that answers have chances"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 does: what a branch does, against its reference. Full: an asking with one branch to each answer, whose shares sum to one on every state. Later: an asking for each answer.
 Full.of: an answer's share on one preparation. Full.named: the answers named another way. NothingLaterTells: all later question shares agree, answer by answer.
 ones: a preparation of rings that read alike. besideIt: one preparation held beside another.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_WhatIsAskedOfChancesWhenAnotherMemberIsHeldBeside
import Definitions.Def_APFSib_RingsThatAllReadAlikeAndTheQuestionThatDoesNothing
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

/-- What a branch does, to the scale of its reference. -/
noncomputable def does (L : ℕ) (S : Branch n) : Matrix (Fin n) (Fin n) ℂ := (L : ℂ)⁻¹ • runNum S

section one_member

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

/-- **An asking with every record kept.** One apparatus, and one branch to each answer. -/
structure Full (eps : ℝ) {n : ℕ} (T : Outs n → List (Hold n)) (k : ℕ) where
  L : ℕ
  S : Fin k → Branch n
  hL : 1 ≤ L
  all : ∀ F : Kept n, ∑ o, share eps T 1 L [S o] F.1 = 1

/-- What is asked afterwards. It may depend on the answer that has come, and it too keeps every record. -/
structure Later (eps : ℝ) {n : ℕ} (T : Outs n → List (Hold n)) (k j : ℕ) where
  L : ℕ
  S : Fin k → Fin j → Branch n
  hL : 1 ≤ L
  all : ∀ o, ∀ F : Kept n, ∑ x, share eps T 1 L [S o x] F.1 = 1

/-- The share of an answer, on one preparation. -/
noncomputable def Full.of (M : Full eps T k) (P : Prep n) (o : Fin k) : ℝ := share eps T 1 M.L [M.S o] (alone P).1

/-- The same asking with its answers named another way. -/
def Full.named (M : Full eps T k) (s : Equiv.Perm (Fin k)) : Full eps T k :=
  ⟨M.L, fun o => M.S (s o), M.hL, fun F => (Equiv.sum_comp s fun o => share eps T 1 M.L [M.S o] F.1).trans (M.all F)⟩

/-- **Told apart by nothing later.** Two trials, a preparation and an asking each. Whatever is asked after an answer returns alike in
both, answer by answer. Every record is an answer, so no record is left out. -/
def NothingLaterTells (M M' : Full eps T k) (P P' : Prep n) : Prop := ∀ o, ∀ r : Question eps T,
  share eps T (r.N * 1) (r.L * M.L) (after r.E [M.S o]) (alone P).1 = share eps T (r.N * 1) (r.L * M'.L) (after r.E [M'.S o]) (alone P').1

end one_member

section two_members

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

/-- A member of `m` rings that read alike. -/
def ones (m : ℕ) (hm : 1 ≤ m) : Prep m := ⟨[fun _ => false], a_single_preparation_is_not_nothing hm _⟩

/-- Two preparations, side by side. -/
def besideIt {m : ℕ} (P : Prep n) (Q : Prep m) : Prep (n * m) := ⟨pairs P.1 Q.1, fun z => by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 P.2
  obtain ⟨a, ha⟩ := Function.ne_iff.1 Q.2
  have := congrFun z (ringAt (i, a))
  rw [pairs_num] at this
  exact (mul_ne_zero hi ha) this⟩

end two_members

end APFSib.ClosingOnTheOccupant
