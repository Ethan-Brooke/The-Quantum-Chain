/-
name: APFSib_rings_that_all_read_alike_are_counted_by_one_branch_that_keeps_some_of_them_and_doing_nothing_returns_the_whole
title: Rings that all read alike are counted by one branch that keeps some of them, and doing nothing returns the whole
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, equal shares and equal chances, Closet b9420d2c0 and a0afe6743, 22 December 2026, on the author's words to him of 16:35, "So one sentence left to born?",
 and 16:45, "There is a proof for this - check math lit."; research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. allAlike_reads: what a diagonal question reads on b rings that all read alike is the mean of its entries.
 2. keeps_some_rings: one branch keeps a chosen set of rings and leaves the others nothing.
 3. whole_share: to do nothing has the share one on every state.
note: Shares only. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_RingsThatAllReadAlikeAndTheQuestionThatDoesNothing
import Theorems.Thm_APFSib_any_state_of_the_fragment_is_made_afresh_from_any_other_by_one_change_of_the_fragment
import Theorems.Thm_APFSib_the_share_of_a_question_after_a_change_is_the_share_of_the_change_and_the_question_run_together
import Theorems.Thm_APFSib_from_two_conditions_on_chances_one_of_bills_and_one_of_runs_questions_with_equal_shares_have_equal_chances_and_with_sums_of_one_the_chances_are_the_shares
import Definitions.Def_APFSib_TheStateThatAChangeMakes
import Definitions.Def_APFSib_AChangeAndThenAQuestionAsOneQuestionAndWhatIsAskedOfChancesThatAreFactsOfTheBills

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

theorem allAlike_reads (b : ℕ) (hb : 1 ≤ b) (d : Fin b → ℂ) : (rho (allAlike b hb).1 * diagonal d).trace = (∑ i, d i) / b := by
  have f : famNum [fun _ : Rd b => false] = fun _ => (1 : ℂ) := by funext i; simp [famNum, phases, ph]
  have o : outerOf (allAlike b hb).1 = vecMulVec (fun _ => 1) (star fun _ => 1) := by
    show outerOf [[fun _ => false]] = _
    rw [outerOf_cons, f]; simp [outerOf]
  have tr : (outerOf (allAlike b hb).1).trace.re = b := by rw [o, trace_vecMulVec]; simp [dotProduct]
  rw [rho, tr, o, smul_mul_assoc, trace_smul, trace]
  simp only [diag_apply, mul_diagonal, vecMulVec_apply, Pi.star_apply, star_one, mul_one, one_mul, smul_eq_mul]
  push_cast; rw [div_eq_inv_mul]

/-- The branch that keeps some rings and leaves the others nothing. One branch, with no record of which ring. -/
theorem keeps_some_rings (b : ℕ) (s : Fin b → Bool) : ∃ S : Branch b, backOf 1 2 [S] = diagonal fun i => if s i then (1 : ℂ) else 0 := by
  obtain ⟨S, hS⟩ := every_doubled_map_is_a_familys (diagonal fun i => if s i then (1 : GaussianInt) else 0)
  refine ⟨S, ?_⟩
  have num : runNum S = (2 : ℂ) • diagonal fun i => if s i then (1 : ℂ) else 0 := by
    rw [hS, two_smul ℤ, two_smul ℂ]
    have : (diagonal fun i => if s i then (1 : GaussianInt) else 0).map GaussianInt.toComplex = diagonal fun i => if s i then (1 : ℂ) else 0 := by
      rw [diagonal_map (map_zero _)]; congr 1; funext i; by_cases h : s i <;> simp [h]
    rw [this]
  rw [backOf_squares]
  simp only [squares, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [num, conjTranspose_smul, smul_mul_smul_comm, diagonal_conjTranspose, diagonal_mul_diagonal, smul_smul]
  have two : ((((2 : ℕ) : ℂ) ^ 2)⁻¹ * (star (2 : ℂ) * 2)) = 1 := by simp; norm_num
  rw [two, one_smul]; congr 1; funext i
  simp only [Pi.star_apply]; split_ifs <;> simp

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

include heps hT in
theorem whole_share (g : ℕ) (F : Kept g) : share eps (T g) 1 1 [[[]]] F.1 = 1 := by
  have b : backOf (n := g) 1 1 [[[]]] = 1 := by simp [backOf, runNum, ract]
  rw [(the_share_is_a_trace eps heps (T g) (hT g) 1 1 le_rfl le_rfl _ F).1, b, mul_one, rho_trace F, Complex.one_re]

end APFSib.ClosingOnTheOccupant
