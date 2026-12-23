/-
name: APFSib_a_branchs_ends_pay_nothing_or_at_least_one_whole_epsilon
title: A branch's ends pay nothing or at least one whole epsilon
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, equal shares and equal chances, Closet b9420d2c0 and a0afe6743, 22 December 2026, on the author's words to him of 16:35, "So one sentence left to born?",
 and 16:45, "There is a proof for this - check math lit."; research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 a_branch_pays_nothing_or_a_whole: on one family of preparations, the score of a branch of closed runs is nought or at least one whole eps.
note: So a small share is never too small to be paid for. This bounds a branch's own score, and not a share: shares come as near to nought or one as asked (Auditor 292, Near292). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Theorems.Thm_APFSib_if_numbers_given_to_questions_on_one_family_of_preparations_meet_four_conditions_of_chances_they_are_the_shares_of_whole_bills_and_the_shares_meet_them
import Definitions.Def_APFSib_WhatIsAskedOfNumbersGivenToQuestionsIfTheyAreToBeChances

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

variable {n : ℕ}

theorem a_familys_number_is_whole (P : List (Outs n)) (i : Fin n) : ∃ g : GaussianInt, famNum P i = g.toComplex := by
  have iw : GaussianInt.toComplex ⟨0, 1⟩ = Complex.I := by rw [GaussianInt.toComplex_def]; simp
  have n1 : GaussianInt.toComplex (-1) = -1 := by rw [map_neg, map_one]
  have ni : GaussianInt.toComplex (-⟨0, 1⟩) = -Complex.I := by rw [map_neg, iw]
  have ph1 : ∀ o : Outs n, ∃ g : GaussianInt, phases o i = g.toComplex := fun o => by
    unfold phases; cases o (i, false) <;> cases o (i, true)
    all_goals simp only [ph]
    all_goals first
      | exact ⟨1, (map_one _).symm⟩
      | exact ⟨-1, n1.symm⟩
      | exact ⟨⟨0, 1⟩, iw.symm⟩
      | exact ⟨-⟨0, 1⟩, ni.symm⟩
  induction P with
  | nil => exact ⟨0, by simp [famNum]⟩
  | cons p P ih =>
      obtain ⟨g, hg⟩ := ph1 p; obtain ⟨g', hg'⟩ := ih
      exact ⟨g + g', by rw [famNum_cons, Pi.add_apply, hg, hg', map_add]⟩

/-- **21. Nothing, or at least one whole `eps`.** -/
theorem a_branch_pays_nothing_or_a_whole (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)
    (S : Branch n) (P : List (Outs n)) : ownScore eps T S P = 0 ∨ eps ≤ ownScore eps T S P := by
  choose g hg using a_familys_number_is_whole (endsAfter S P)
  have e : ownScore eps T S P = eps * ((∑ i, (g i).norm : ℤ) : ℝ) := by
    rw [ownScore, runScore_eq eps T hT]
    congr 1
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← endsAfter_num, dotProduct, Complex.re_sum]
    simp only [Pi.star_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hg i, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, GaussianInt.intCast_real_norm]
  have nn : 0 ≤ ∑ i, (g i).norm := Finset.sum_nonneg fun i _ => GaussianInt.norm_nonneg _
  rcases nn.eq_or_lt with h | h
  · left; rw [e, ← h]; simp
  · right; rw [e]
    have : (1 : ℝ) ≤ ((∑ i, (g i).norm : ℤ) : ℝ) := by exact_mod_cast h
    nlinarith

end APFSib.ClosingOnTheOccupant
