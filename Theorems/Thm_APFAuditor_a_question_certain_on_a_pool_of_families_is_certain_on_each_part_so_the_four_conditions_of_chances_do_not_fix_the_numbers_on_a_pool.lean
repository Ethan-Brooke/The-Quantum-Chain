/-
name: APFAuditor_a_question_certain_on_a_pool_of_families_is_certain_on_each_part_so_the_four_conditions_of_chances_do_not_fix_the_numbers_on_a_pool
title: A question certain on a pool of families is certain on each part, so the four conditions of chances do not fix the numbers on a pool
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 292, checks on the closing theorem and on equal shares, Closet 994fea0da, auditor/292/check, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. weighted, pool: the share on two states pooled, times the pool's mass, is the sum of the two shares, each times its own mass.
 2. certainParts: if a question has the share one on the pool, it has it on each part.
 3. both, distinct: the shares of either part meet the four conditions of row 4359's `Chances` on the pool. If the parts differ, so do these two sets of numbers.
note: A limit of row 4360, which speaks of one family of preparations, as its title says. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFAuditor_TwoStatesPooledTheirMassesAndTheShareAsAnAnswer
import Theorems.Thm_APFSib_if_numbers_given_to_questions_on_one_family_of_preparations_meet_four_conditions_of_chances_they_are_the_shares_of_whole_bills_and_the_shares_meet_them
import Definitions.Def_APFSib_WhatIsAskedOfNumbersGivenToQuestionsIfTheyAreToBeChances

set_option autoImplicit false

namespace APFAuditor.Mix292

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

open APFSib.ClosingOnTheOccupant

variable {n : ℕ} (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include heps hT in
theorem weighted (F : Kept n) (q : Question eps T) :
    mass F * ans eps T F q = (outerOf F.1 * backOf q.N q.L q.E).trace.re := by
  rw [ans, (the_share_is_a_trace eps heps T hT q.N q.L q.hN q.hL q.E F).1,
    rho, smul_mul_assoc, trace_smul, smul_eq_mul, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_inv_cancel_left₀ (outerOf_big F.2).ne' _

include heps hT in
theorem pool (F G : Kept n) (q : Question eps T) :
    (mass F + mass G) * ans eps T (joined F G) q =
      mass F * ans eps T F q + mass G * ans eps T G q := by
  have m : mass (joined F G) = mass F + mass G := by
    simp only [mass, joined, outerOf_append, trace_add, Complex.add_re]
  rw [← m, weighted eps heps T hT, weighted eps heps T hT, weighted eps heps T hT]
  simp only [joined, outerOf_append, add_mul, trace_add, Complex.add_re]

include heps hT in
theorem certainParts (F G : Kept n) (q : Question eps T) (h : ans eps T (joined F G) q = 1) :
    ans eps T F q = 1 ∧ ans eps T G q = 1 := by
  have a : 0 < mass F := outerOf_big F.2
  have b : 0 < mass G := outerOf_big G.2
  have c : ans eps T F q ≤ 1 := q.most F
  have d : ans eps T G q ≤ 1 := q.most G
  have e := pool eps heps T hT F G q
  rw [h, mul_one] at e
  constructor
  · by_contra ne
    linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne c ne) a, mul_le_mul_of_nonneg_left d b.le]
  · by_contra ne
    linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne d ne) b, mul_le_mul_of_nonneg_left c a.le]

/-- The same four conditions allow both assignments on the pooled preparation. -/
theorem both (F G : Kept n) :
    Chances eps heps T hT (ans eps T F) (joined F G) ∧
    Chances eps heps T hT (ans eps T G) (joined F G) := by
  have a := the_shares_are_chances eps heps T hT F
  have b := the_shares_are_chances eps heps T hT G
  exact ⟨⟨a.nonneg, a.together, a.same, fun q h => (certainParts eps heps T hT F G q h).1⟩,
    ⟨b.nonneg, b.together, b.same, fun q h => (certainParts eps heps T hT F G q h).2⟩⟩

theorem distinct (F G : Kept n) (q : Question eps T) (h : ans eps T F q ≠ ans eps T G q) :
    ∃ f g, Chances eps heps T hT f (joined F G) ∧ Chances eps heps T hT g (joined F G) ∧ f ≠ g :=
  ⟨_, _, (both eps heps T hT F G).1, (both eps heps T hT F G).2, fun e => h (congrFun e q)⟩

end APFAuditor.Mix292
