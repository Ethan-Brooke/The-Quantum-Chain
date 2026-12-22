/-
name: APFBuilder_K3s_loops_are_made_of_full_runs_from_the_seat_on_the_same_rings_each_at_no_more_than_the_whole_bill_and_so_is_the_later_test_that_sees_a_turn
title: K3's loops are made of full runs from the seat on the same rings, each at no more than the whole bill, and so is the later test that sees a turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 22 December 2026, LoopRuns622, written beside Sib's K3 packet (Closet 20b1b7c8e) with the Auditor's entries (284); research, carried
 under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 On the rebuilt occupant, with the Auditor's entry: the bill of one full run from the seat, less half of the whole bill.
 1. a_loop_in_full_runs: a family is a loop against L exactly when, for every preparation and every test, the entries of going and walking back,
    member by member, add up to L times L entries of doing nothing, either way about.
 2. a_question_after_a_loop_is_one_question: what a question returns after a loop is the ratio of two sums of entries. In each the loop is done
    before the question and walked back after it, in one closed run for each choice of members.
 3. a_later_test_sees_every_turn_in_full_runs: with two or more rings, whatever turn of one ring against the others a loop makes, but none, there
    are a merged preparation and a question for which that ratio differs from the ratio with no loop. Both lower sums are above nought. Every
    entry is one full run on the same rings: it starts at the seat with an empty book, it is allowed, and it pays e for each output drawn, no
    more than the whole bill of 2 n e.
note: Beside Sib's row 4186, whose clauses are said of completed scores. The runs are separate launches, and are not said to fit one whole bill together. That their scores are added is record 252's merging. The rebuilt occupant only. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_K3_on_the_rebuilt_occupant_its_clauses_together_on_the_fragment_of_K1_and_K2_with_the_circle_read_to_any_fineness_as_a_closure
import Theorems.Thm_APFAuditor_each_entry_of_K2s_comparison_is_one_full_run_from_the_seat_on_the_same_rings_and_the_ratio_of_the_two_sums_is_the_states_reading
import Definitions.Def_APFAuditor_TheFullWordOfOneEntryFromTheSeatWhatItDrawsWhatItPaysAndTheTableOfAFamily

set_option autoImplicit false

namespace APFBuilder.LoopRuns622

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun APFSib.K3OnTheOccupant APFAuditor.Fixed284

variable {n : ℕ} (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)
  (T : Outs n → List (Hold n)) (hT : ∀ q, Tests (T q) q)

include hT in
/-- A family's completed score is the sum of its members' entries, each one full run from the seat. -/
theorem a_familys_score_is_a_sum_of_full_runs (S : List (List (RMove n))) (q p : Outs n) :
    runScore (e : ℝ) T [q] S [p] = (S.map fun w => entry e T q w p).sum := by
  rw [APFBuilder.K2OneRun.a_familys_score_is_its_members_sum _ T hT]
  simp [entry_eq]

include hT in
/-- The Auditor's table is the score of a family on a merged preparation. -/
theorem a_table_is_a_score (P : List (Outs n)) (S : List (List (RMove n))) : table e T P S = runScore (e : ℝ) T P S P := by
  rw [APFBuilder.K2OneRun.a_familys_score_is_its_members_sum _ T hT]
  simp only [APFAuditor.Fixed284.table, entry_eq]

include hT in
/-- **1. A loop, said of full runs.** A family is undone by its walk back exactly when, for every preparation and every test,
the entries of going and walking back, member by member, add up to `L * L` entries of doing nothing, either way about. -/
theorem a_loop_in_full_runs (he : 0 < e) (L : ℕ) (S : List (List (RMove n))) :
    IsLoop (e : ℝ) T L S ↔ 1 ≤ L ∧ ∀ q p : Outs n,
      ((then_ S (back S)).map fun w => entry e T q w p).sum = (L * L : ℕ) * entry e T q [] p ∧
      ((then_ (back S) S).map fun w => entry e T q w p).sum = (L * L : ℕ) * entry e T q [] p := by
  have en : (0 : ℝ) < e := by exact_mod_cast he
  have k := fun A B => (strongly_equivalent_exactly_when_scored_alike (e : ℝ) en T hT A B).1
  have r : ∀ q p : Outs n, runScore (e : ℝ) T [q] (reference n (L * L)) [p] = (L * L : ℕ) * entry e T q [] p := by
    intro q p
    rw [a_familys_score_is_a_sum_of_full_runs e T hT]
    simp [reference]
  unfold IsLoop
  rw [k, k]
  refine and_congr_right fun _ => ⟨fun h q p => ⟨?_, ?_⟩, fun h => ⟨fun q p => ?_, fun q p => ?_⟩⟩
  · rw [← r, ← h.1 q p, a_familys_score_is_a_sum_of_full_runs e T hT]
  · rw [← r, ← h.2 q p, a_familys_score_is_a_sum_of_full_runs e T hT]
  · rw [r, a_familys_score_is_a_sum_of_full_runs e T hT]; exact (h q p).1
  · rw [r, a_familys_score_is_a_sum_of_full_runs e T hT]; exact (h q p).2

include hT in
/-- What a question returns after a loop is what the loop, the question and the loop walked back return together: the walk
back takes the loop into the question. Every member of the longer family is one closed run. -/
theorem a_question_after_a_loop_is_one_question (he : 0 < e) (N : ℕ) (S A : List (List (RMove n))) (P : List (Outs n)) :
    shareAt (e : ℝ) T N (endsAfter S P) A =
      table e T P (through (back S) (reference n N ++ A) S) / table e T P (through (back S) (reference n N ++ reference n N) S) := by
  have en : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have pull : ∀ B, table e T P (through (back S) B S) = runScore (e : ℝ) T (endsAfter S P) B (endsAfter S P) := by
    intro B
    rw [a_table_is_a_score e T hT, runScore_eq _ T hT, runScore_eq _ T hT, runNum_through, back, runNum_back, endsAfter_num]
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rw [shareAt, paidAt, paidAt, pull, pull]

include hC hT in
/-- **2. A later test sees every turn of one ring, in full runs.** Two or more rings read against ring 0. Whatever turn of one
ring against the others a loop makes, but none, there are a merged preparation and a question for which two ratios differ:
the one with the loop done before the question and walked back after it, and the one without. Both ratios are of sums of
entries, and both lower sums are above nought. Each entry is one full run on the same rings: it starts at the seat with an
empty book, prepares, does one member of the loop, one of the question and one of the loop walked back, turns to the test, and
draws what reads marked. It is allowed, and it pays `e` for each output drawn, no more than the whole bill of `2 n e`. -/
theorem a_later_test_sees_every_turn_in_full_runs (he : 0 < e) (hn : 2 ≤ n) (r : Fin n) (z : ℂ) (hz : z ≠ 1) (L : ℕ)
    (S : List (List (RMove n))) (hS : LoopNum L S) (hr : turnOf L S = turnOne r z) :
    (∃ (P : List (Outs n)) (q : List (RMove n)),
      0 < table e T P (through (back S) (reference n 1 ++ reference n 1) S) ∧ 0 < table e T P (reference n 1 ++ reference n 1) ∧
      table e T P (through (back S) (reference n 1 ++ [q]) S) / table e T P (through (back S) (reference n 1 ++ reference n 1) S) ≠
        table e T P (reference n 1 ++ [q]) / table e T P (reference n 1 ++ reference n 1)) ∧
    ∀ (q : Outs n) (w : List (RMove n)) (p : Outs n),
      let l := moves T q w p
      let D := selected T q w p
      (∃ y : StM m n, Executes (stepM m) (testWord l D) (seatM m n) y ∧ y.2 = D) ∧
        CtM m e C n (seatM m n) ⟨n, testWord l D⟩ ∧ calibration e n (resource n ⟨n, testWord l D⟩) = e * D.card ∧
        (e * D.card : NNReal) ≤ e * (2 * n : ℕ) := by
  have en : (0 : ℝ) < e := by exact_mod_cast he
  constructor
  · obtain ⟨P, q, h⟩ := a_later_test_sees_every_turn_of_one_ring hn (e : ℝ) en T hT r z hz L S hS hr
    have hP : famNum P ≠ 0 := by
      intro h0
      apply h
      have h1 : famNum (endsAfter S P) = 0 := by rw [endsAfter_num, h0, mulVec_zero]
      rw [shareAt, shareAt, paidAt_eq _ T hT, paidAt_eq _ T hT, paidAt_eq _ T hT, paidAt_eq _ T hT, h0, h1]
    have l0 : (0 : ℝ) < L := by exact_mod_cast hS.1
    have hSP : famNum (endsAfter S P) ≠ 0 := by
      intro h0
      apply hP
      rw [endsAfter_num] at h0
      have h1 := congrArg ((runNum S)ᴴ *ᵥ ·) h0
      simp only [mulVec_mulVec, hS.2, mulVec_zero, smul_mulVec, one_mulVec] at h1
      exact (smul_eq_zero.1 h1).resolve_left (by positivity)
    have low : ∀ Q : List (Outs n), famNum Q ≠ 0 → 0 < runScore (e : ℝ) T Q (reference n 1 ++ reference n 1) Q := by
      intro Q hQ
      have s := the_ledger_form_is_positive (famNum Q) hQ
      rw [runScore_eq _ T hT, runNum_append, reference_num, ← add_smul, map_smul, smul_eq_mul]
      positivity
    have pull : ∀ B, table e T P (through (back S) B S) = runScore (e : ℝ) T (endsAfter S P) B (endsAfter S P) := by
      intro B
      rw [a_table_is_a_score e T hT, runScore_eq _ T hT, runScore_eq _ T hT, runNum_through, back, runNum_back, endsAfter_num]
      simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    refine ⟨P, q, by rw [pull]; exact low _ hSP, by rw [a_table_is_a_score e T hT]; exact low _ hP, ?_⟩
    rw [← a_question_after_a_loop_is_one_question e T hT he 1 S [q] P, a_table_is_a_score e T hT, a_table_is_a_score e T hT]
    exact h
  · intro q w p l D
    obtain ⟨⟨_, y, _, _, h1, h2, _⟩, h3, h4⟩ := entire m e C hC T q w p
    refine ⟨⟨y, h1, h2⟩, h3, h4, ?_⟩
    have c : D.card ≤ 2 * n := by
      have := Finset.card_le_univ D
      simpa [Rd, Fintype.card_prod, mul_comm] using this
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast c) zero_le

end APFBuilder.LoopRuns622
