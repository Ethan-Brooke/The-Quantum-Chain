/-
name: APFAuditor_With_what_is_read_adding_in_each_agreement_of_the_total_alone_gives_the_pairs_of_the_two_numbers_and_one_common_turn
title: With what is read adding in each, agreement of the total alone gives the pairs of the two numbers and one common turn
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 300 (Closet auditor/300), 23 December 2026, 13:21, her answer to Sib 670; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 reduced, joint: row 4754's result, with no more asked of the rings between than that their total agree.
note: That the total agrees at equal ends is a premise, and so is that what is read adds in the family of each. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_WhatIsReadOfTwoAsAFixedSignedSumWhoseTotalGoesByThePair
import Theorems.Thm_APFAuditor_If_only_the_total_of_a_fixed_signed_sum_of_rings_agrees_at_equal_ends_of_two_the_rings_that_a_round_turns_over_cancel_and_those_left_stand_by_how_the_two_stand
import Definitions.Def_APFAuditor_RunsOfStepsOfEitherOfTwoAndRingsThatFollowThem

set_option autoImplicit false

namespace APFAuditor.Paths300

open APFSib.PutTogether APFSib.ThisIsAdditivity APFSib.Proposition

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
theorem reduced (J : Family V → Family W → GaussianInt) (a : TotalOnly J) : OfRings J := by
  intro k l
  obtain ⟨n,w,r,d,e⟩ := a k l
  obtain ⟨T,g,t⟩ := trim w r d (fun v => J {(k,v.1)} {(l,v.2)}) Finset.univ e
  refine ⟨n,fun i => if i ∈ T then w i else 0, fun i => if i ∈ T then chart (r i) else fun _ _ => rest,
    fun i => ?_,fun x y => ?_⟩
  · dsimp only
    by_cases m : i ∈ T
    · rw [if_pos m]
      exact between (d i) (g i m)
    · rw [if_neg m]
      exact ⟨fun _ _ => Or.inl rfl,fun _ _ => Or.inl rfl⟩
  · have eq := t (go (x,y))
    rw [reach] at eq
    refine eq.symm.trans ?_
    unfold total
    symm
    exact (Finset.sum_subset (Finset.subset_univ T) (by intro i _ m; simp [m])).symm.trans
      (Finset.sum_congr rfl (fun i hi => by simp [hi,chart]))

theorem joint (J : Family V → Family W → GaussianInt) (a : ReadsEach J) (h : TotalOnly J) :
    (∃ c : V → W → GaussianInt, ∀ s t, J s t = ∑ k, ∑ l, c k l * (number s k * number t l)) ∧
    ∀ s t, J (stepped s) t = I * J s t ∧ J s (stepped t) = I * J s t ∧ J (stepped s) (stepped t) = -J s t :=
  ⟨pairs_of_their_two_numbers J a (reduced J h), a_turn_of_either J a (reduced J h)⟩

end APFAuditor.Paths300
