/-
name: APFBuilder_An_event_with_too_few_nothings_beside_it_is_no_change_and_with_too_many_no_question_and_there_is_one_that_no_number_of_nothings_makes_a_change
title: An event with too few nothings beside it is no change and with too many no question and there is one that no number of nothings makes a change
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, session EthanBrooke-01WrrBvu, 25 December 2026, for the seven cases that fail in the book The Quantum Chain, stated as the pull-back seat asked (25 December, 18:07). Carried on the author's word of 25 December, 18:25 ("Yes"), given for when the Auditor had passed it. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Chapter 16 of the book, on two data rings. The first branch is three nothings and two heading turns merged, against one reference of four times nothing: with j nothings beside it the event returns 13 and j, over 16, on every state. The other is nothing merged with the first ring knocked once.
 Proved here: size_is, size_nonneg, size_pos, own_is, own_reference, all_branches, one_share_on_every_state, does_heading, allAsk_with, first_branch_asks, what_the_first_branch_returns_with_j_nothings, there_is_a_state, a_question_up_to_three_and_a_change_at_three_alone, lopsided_asks, asks_is, what_the_lopsided_event_asks, what_it_returns_ring_by_ring, a_half_at_the_first_ring_and_the_whole_at_the_second, an_event_that_no_nothings_mend.
note: Passed by Auditor 348 (25 December 2026) as research, by comparison with draft 0.41 of the book, before this landing. Her limits: the first branch takes any run that reads as the heading turn, against one reference of four times nothing, on families kept apart of which one at least has a number that is not nought. The question exists just up to three nothings and the change just at three, for that reference. For the other event no reference makes both rings one. The tests are matched ones (MarksAll), and the price is not nought. Research under record 196: a case that fails, for the book. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_HowBigAFamilysNumberIsAndWhatAnEventsBranchesAskAndTwoEventsWithNothingsBesideThem
import Theorems.Thm_APFBuilder_One_number_can_have_two_bills_and_more_asked_than_the_reference_goes_past_the_whole_and_below_nought_so_half_the_full_bill_is_taken_off_and_the_bound_on_runs_is_needed
import Definitions.Def_APFBuilder_AFormWithEveryDataRingKnockedTwiceAndAFamilyTestedByOneFormAndThreePagesOfTwoDataRings

set_option autoImplicit false

namespace APFSib.Lines

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K5OnTheOccupant APFSib.DrawnOccupant APFMark.Inside APFBuilder.FamiliesAsForms APFBuilder.Derived662 APFBuilder.Derived661

open scoped ComplexOrder

variable {n : ℕ} {eps : ℝ} {T : Outs n → DataRun n}

theorem size_is (P : Fam n) : size P = (star (number P) ⬝ᵥ number P).re := by show (star (number P) ⬝ᵥ (1 *ᵥ number P)).re = _; rw [one_mulVec]

theorem size_nonneg (P : Fam n) : 0 ≤ size P := by rw [size_is]; exact (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg (number P))).1

theorem size_pos {P : Fam n} (h : number P ≠ 0) : 0 < size P := by rw [size_is]; exact (Complex.pos_iff.1 (dotProduct_star_self_pos_iff.2 h)).1

/-- what a branch returns, off the number and the matrix -/
theorem own_is (hT : MarksAll T) (S : List (DataRun n)) (P : Fam n) : own eps T S P = eps * twoEnded (number P) (number P) ((num S)ᴴ * num S) := by
  rw [own, score_eq hT, number_after]
  congr 1
  show (star (num S *ᵥ number P) ⬝ᵥ (num S *ᵥ number P)).re = (star (number P) ⬝ᵥ (((num S)ᴴ * num S) *ᵥ number P)).re
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

theorem own_reference (hT : MarksAll T) (L : ℕ) (P : Fam n) : own eps T (List.replicate L nothing) P = eps * ((L : ℝ) ^ 2 * size P) := by
  rw [own_is hT, words_nothing, show ((L : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ * ((L : ℂ) • 1) = ((L : ℝ) ^ 2) • 1 by ext i j; simp [Matrix.one_apply, pow_two], map_smul, smul_eq_mul, size]

theorem all_branches (hT : MarksAll T) (E : Ev n) (F : List (Fam n)) :
    (E.map fun S => (F.map fun P => own eps T S P).sum).sum = eps * (F.map fun P => twoEnded (number P) (number P) (allAsk E)).sum := by
  induction E with
  | nil => simp [allAsk]
  | cons S E ih =>
    rw [List.map_cons, List.sum_cons, ih, show allAsk (S :: E) = (num S)ᴴ * num S + allAsk E from by simp [allAsk]]
    simp only [own_is hT, map_add, List.sum_map_add, List.sum_map_mul_left, mul_add]

/-- where an event asks every ring for one part `c`, that is its share of whole bills on every state -/
theorem one_share_on_every_state (h : eps ≠ 0) (hT : MarksAll T) {N L : ℕ} (hL : 1 ≤ L) {E : Ev n} {c : ℝ} (hE : allAsk E = c • 1) (F : KeptApart n) :
    shareOf eps T N L E F.1 = c / (N * (L : ℝ) ^ 2) := by
  obtain ⟨F, P, hP, hn⟩ := F
  have w : 0 < (F.map size).sum := by
    have m : size P ≤ (F.map size).sum := List.single_le_sum (by intro x hx; obtain ⟨Q, _, rfl⟩ := List.mem_map.1 hx; exact size_nonneg Q) _ (List.mem_map_of_mem hP)
    exact (size_pos hn).trans_le m
  have l : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have a : (F.map fun P => twoEnded (number P) (number P) (allAsk E)).sum = c * (F.map size).sum := by
    rw [hE, ← List.sum_map_mul_left]; congr 1; exact List.map_congr_left fun P _ => by rw [map_smul, smul_eq_mul, size]
  have b : (F.map fun P => own eps T (List.replicate L nothing) P).sum = eps * ((L : ℝ) ^ 2 * (F.map size).sum) := by
    simp only [own_reference hT, List.sum_map_mul_left]
  show (E.map fun S => (F.map fun P => own eps T S P).sum).sum / (N * (F.map fun P => own eps T (List.replicate L nothing) P).sum) = _
  rw [all_branches hT, a, b]
  by_cases hN : (N : ℝ) = 0
  · simp [hN]
  · field_simp

theorem does_heading {h : DataRun 2} (hh : IsHeadingTurn 0 1 h) : does h = !![0, -1; 1, 0] := by
  symm; apply does_is_settled; intro x
  have nb : ∀ a b : Bool, ph (!a) (!b) = -ph a b := by intro a b; cases a <;> cases b <;> simp [ph]
  funext r; fin_cases r
  · simp [phases, mulVec, dotProduct, Fin.sum_univ_two, (hh x _).1, nb]
  · simp [phases, mulVec, dotProduct, Fin.sum_univ_two, (hh x _).2.1]

theorem allAsk_with (S : List (DataRun n)) (j : ℕ) : allAsk (withNothings S j) = (num S)ᴴ * num S + (j : ℝ) • 1 := by
  rw [allAsk, withNothings, List.map_cons, List.sum_cons, List.map_replicate, List.sum_replicate, num_nothing, conjTranspose_one, Matrix.one_mul]
  congr 1; ext; simp

theorem first_branch_asks {h : DataRun 2} (hh : IsHeadingTurn 0 1 h) (j : ℕ) : allAsk (withNothings (firstBranch h) j) = (13 + j : ℝ) • 1 := by
  have m : num (firstBranch h) = !![3, -2; 2, 3] := by
    rw [firstBranch, num_cons, num_cons, num_cons, num_cons, num_cons, does_heading hh, does_eq, mat_nothing.1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [num] <;> norm_num
  rw [allAsk_with, m, add_smul]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

/-- **what the first branch returns with `j` nothings beside it:** `(13 + j) / 16` on every state -/
theorem what_the_first_branch_returns_with_j_nothings (he : eps ≠ 0) {T : Outs 2 → DataRun 2} (hT : MarksAll T) {h : DataRun 2} (hh : IsHeadingTurn 0 1 h) (j : ℕ) (F : KeptApart 2) :
    shareOf eps T 1 4 (withNothings (firstBranch h) j) F.1 = (13 + j) / 16 := by
  rw [one_share_on_every_state he hT (by norm_num) (first_branch_asks hh j)]; norm_num

theorem there_is_a_state (hn : 0 < n) : Nonempty (KeptApart n) :=
  ⟨⟨[alone ⟨0, hn⟩], _, List.mem_singleton_self _, fun h => by have := congrFun (number_alone ⟨0, hn⟩) ⟨0, hn⟩; rw [h] at this; simp at this⟩⟩

/-- so it is a question for up to three nothings and no more, and a change at three alone -/
theorem a_question_up_to_three_and_a_change_at_three_alone (he : eps ≠ 0) {T : Outs 2 → DataRun 2} (hT : MarksAll T) {h : DataRun 2} (hh : IsHeadingTurn 0 1 h) (j : ℕ) :
    ((∃ q : Question eps T, q.N = 1 ∧ q.L = 4 ∧ q.E = withNothings (firstBranch h) j) ↔ j ≤ 3) ∧
      ((∃ q : Change eps T, q.N = 1 ∧ q.L = 4 ∧ q.E = withNothings (firstBranch h) j) ↔ j = 3) := by
  obtain ⟨F₀⟩ := there_is_a_state (n := 2) (by norm_num)
  have s := what_the_first_branch_returns_with_j_nothings he hT hh j
  refine ⟨⟨?_, fun i => ⟨⟨1, 4, withNothings (firstBranch h) j, le_rfl, by norm_num, fun F => ?_⟩, rfl, rfl, rfl⟩⟩, ⟨?_, fun i => ⟨⟨1, 4, withNothings (firstBranch h) j, le_rfl, by norm_num, fun F => ?_⟩, rfl, rfl, rfl⟩⟩⟩
  · rintro ⟨⟨N, L, E, _, _, m⟩, rfl, rfl, rfl⟩
    have := m F₀; rw [s] at this
    have : (j : ℝ) ≤ 3 := by linarith
    exact_mod_cast this
  · rw [s]; have : (j : ℝ) ≤ 3 := by exact_mod_cast i
    linarith
  · rintro ⟨⟨N, L, E, _, _, m⟩, rfl, rfl, rfl⟩
    have := m F₀; rw [s] at this
    have : (j : ℝ) = 3 := by linarith
    exact_mod_cast this
  · rw [s, i]; norm_num

theorem lopsided_asks (j : ℕ) : allAsk (withNothings lopsided j) = !![2 + (j : ℂ), 0; 0, 4 + (j : ℂ)] := by
  have k : does (DrawnOccupant.own (0 : Fin 2) 1) = !![Complex.I, 0; 0, 1] := by
    rw [does_eq, (DataRun.mat_of (u := DrawnOccupant.own (0 : Fin 2) 1) (own_line_does 0 1)).1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ract, rmat, D, List.replicate]
  have m : num lopsided = !![1 + Complex.I, 0; 0, 2] := by
    rw [lopsided, num_cons, num_cons, k, does_eq, mat_nothing.1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [num]
    norm_num
  rw [allAsk_with, m]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

theorem asks_is (N L : ℕ) (E : Ev n) : asks N L E = ((1 / ((N : ℝ) * (L : ℝ) ^ 2) : ℝ) : ℂ) • allAsk E := rfl

/-- against one reference of two times nothing it asks a half at the first ring and the whole at the second, and each nothing beside it adds a quarter at both -/
theorem what_the_lopsided_event_asks (j : ℕ) : asks 1 2 (withNothings lopsided j) = !![1 / 2 + (j : ℂ) / 4, 0; 0, 1 + (j : ℂ) / 4] := by
  rw [asks_is, lopsided_asks]
  ext i k; fin_cases i <;> fin_cases k <;> simp <;> ring

/-- on a family that reads at one ring alone, this event with `j` nothings beside it returns `2 + j` at the first ring and `4 + j` at the second, over the reference -/
theorem what_it_returns_ring_by_ring (he : eps ≠ 0) {T : Outs 2 → DataRun 2} (hT : MarksAll T) (j : ℕ) {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (r : Fin 2) :
    shareOf eps T N L (withNothings lopsided j) [alone r] = (2 + 2 * (r : ℝ) + j) / (N * (L : ℝ) ^ 2) := by
  have l : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have nn : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have q : twoEnded (number (alone r)) (number (alone r)) (allAsk (withNothings lopsided j)) = 4 * (2 + 2 * (r : ℝ) + j) := by
    rw [lopsided_asks, number_alone]
    fin_cases r <;> simp [twoEnded, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have s : size (alone r) = 4 := by
    rw [size_is, number_alone]; simp [dotProduct_single]; norm_num
  rw [shareOf, all_branches hT]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, own_reference hT, q, s]
  field_simp

/-- so against one reference of two times nothing, a half and a quarter for each nothing at the first ring, and the whole and as much at the second -/
theorem a_half_at_the_first_ring_and_the_whole_at_the_second (he : eps ≠ 0) {T : Outs 2 → DataRun 2} (hT : MarksAll T) (j : ℕ) :
    shareOf eps T 1 2 (withNothings lopsided j) [alone 0] = 1 / 2 + j / 4 ∧ shareOf eps T 1 2 (withNothings lopsided j) [alone 1] = 1 + j / 4 := by
  rw [what_it_returns_ring_by_ring he hT j le_rfl (by norm_num), what_it_returns_ring_by_ring he hT j le_rfl (by norm_num)]
  constructor <;> norm_num <;> ring

/-- **an event that no nothings mend.** However many nothings are put beside it, and against whatever reference, it does not return the whole on every state -/
theorem an_event_that_no_nothings_mend (he : eps ≠ 0) {T : Outs 2 → DataRun 2} (hT : MarksAll T) (j : ℕ) :
    (∀ N L : ℕ, asks N L (withNothings lopsided j) ≠ 1) ∧ ¬ ∃ q : Change eps T, q.E = withNothings lopsided j := by
  have ne : ∀ c : ℂ, c • allAsk (withNothings lopsided j) ≠ 1 := fun c e => by
    rw [lopsided_asks] at e
    have a := congrFun (congrFun e 0) 0
    have b := congrFun (congrFun e 1) 1
    simp at a b
    have z : c = 0 := by linear_combination (b - a) / 2
    rw [z] at a; simp at a
  refine ⟨fun N L e => ne _ (by rw [← asks_is]; exact e), ?_⟩
  rintro ⟨⟨N, L, E, hN, hL, m⟩, rfl⟩
  have one := what_it_returns_ring_by_ring he hT j hN hL
  have nz : ∀ r : Fin 2, number (alone r) ≠ 0 := fun r h => by have := congrFun (number_alone r) r; rw [h] at this; simp at this
  have a := m ⟨[alone 0], _, List.mem_singleton_self _, nz 0⟩
  have b := m ⟨[alone 1], _, List.mem_singleton_self _, nz 1⟩
  have a' := (one 0).symm.trans a
  have b' := (one 1).symm.trans b
  have d : (N : ℝ) * (L : ℝ) ^ 2 ≠ 0 := by
    have l : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
    have nn : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    positivity
  rw [div_eq_one_iff_eq d] at a' b'
  simp at a' b'; linarith

end APFSib.Lines
