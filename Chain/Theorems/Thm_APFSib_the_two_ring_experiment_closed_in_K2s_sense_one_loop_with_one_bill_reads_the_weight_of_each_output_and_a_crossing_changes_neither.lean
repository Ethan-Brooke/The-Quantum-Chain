/-
name: APFSib_the_two_ring_experiment_closed_in_K2s_sense_one_loop_with_one_bill_reads_the_weight_of_each_output_and_a_crossing_changes_neither
title: The two-ring experiment closed in K2's sense: one loop with one bill reads the weight of each output, and a crossing changes neither
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet 4807034c6, 22 December 2026, on APF SEO 001, which the author asked her at 10:26 to discuss; research, not reviewed by the Auditor,
 carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 On the rebuilt occupant with two rings read against ring 0, for APF SEO's experiment:
 1. weights_are_readings: the first output's squared size is the state's reading of the effect of the exchange of the rings, and the second's of the
    effect of the crossing.
 2. one_loop_reads_each_weight: from the seat, prepare, exchange or cross, go back, and draw what reads marked. The share of the whole bill that this
    pays is the weight. The two shares add to one.
 3. the_crossing_goes_through_both_questions: a crossing put before either question changes neither. A quarter turn of one ring does.
 4. five_rows: the experiment's five rows come out as (1, 0), (1/2, 1/2), (0, 1), (1/2, 1/2) and (1, 0).
note: Sib: the weights are shares of bills, and not frequencies. Two rings of one occupant, not P10's two occupants. It rests on the K2 rows, which the Auditor has not passed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheExchangeTheCrossingAndTheQuarterTurnOfTwoRingsAsRunsAndTheTwoOutputs
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_every_merged_score_is_one_run_with_one_bill_when_the_members_are_held_side_by_side_on_rings_of_their_own
import Definitions.Def_APFSib_ManyReadingsHeldSideBySideOnRingsOfTheirOwnAndTheOneRunThatDoesThemAll

set_option autoImplicit false

namespace APFSib.WhichOutput

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose

theorem swap_num : ract swapRun = !![0, 1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapRun, ract, rmat, P]

theorem cross_num : ract crossRun = !![0, -1; -1, 0] := by
  have a : ract ([RMove.knock 1, RMove.knock 1] ++ ([RMove.knock 0, RMove.knock 0] ++ swapRun)) = !![0, -1; -1, 0] := by
    rw [ract_app, ract_app, swap_num, show [RMove.knock (1 : Fin 2), RMove.knock 1] = List.replicate 2 (RMove.knock 1) from rfl,
      show [RMove.knock (0 : Fin 2), RMove.knock 0] = List.replicate 2 (RMove.knock 0) from rfl, knocks_of_one_ring, knocks_of_one_ring]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, diagonal, Function.update]
  exact a

theorem turn_num : ract turnRun = !![1, 0; 0, Complex.I] := by
  rw [show turnRun = List.replicate 1 (RMove.knock (1 : Fin 2)) from rfl, knocks_of_one_ring]
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagonal, Function.update]

theorem reading_of (p : Outs 2) (w : List (RMove 2)) :
    stateOf ⟨[p], a_single_preparation_is_not_nothing one_le_two p⟩ (effect w) =
      1 / 2 + twoEnded (phases p) (phases p) (ract w) / 4 := by
  have one : famNum [p] = phases p := by simp [famNum]
  have u : ∀ r, star (phases p r) * phases p r = 1 := fun r => by
    unfold phases; cases p (r, false) <;> cases p (r, true) <;> simp [ph]
  have a : twoEnded (phases p) (phases p) 1 = 2 := by
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk, one_mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply, u]; norm_num
  simp only [stateOf, one, LinearMap.smul_apply, a, effect, map_add, map_smul, twoEnded_adj, smul_eq_mul]
  ring

/-- **1. Each output's weight is a state's reading of one run's effect:** the exchange for the first output, and the
crossing itself for the second. -/
theorem weights_are_readings (p : Outs 2) :
    stateOf ⟨[p], a_single_preparation_is_not_nothing one_le_two p⟩ (effect swapRun) = Complex.normSq (ampZero p) ∧
      stateOf ⟨[p], a_single_preparation_is_not_nothing one_le_two p⟩ (effect crossRun) = Complex.normSq (ampOne p) := by
  rw [reading_of, reading_of, swap_num, cross_num]
  simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, ampZero, ampOne]
  unfold phases
  cases p (0, false) <;> cases p (0, true) <;> cases p (1, false) <;> cases p (1, true) <;>
    constructor <;> simp [ph, Complex.normSq_apply] <;> norm_num

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

include hC in
/-- **2. One loop with one bill reads each weight.** From the seat, prepare through any run `b`, exchange the rings (or
cross them), go back through `b`, and draw what then reads marked. What is paid, over the whole bill, is the weight of the
first output (or of the second). No squaring, and no other test, is needed. -/
theorem one_loop_reads_each_weight (he : 0 < e) (b : List (RMove 2)) :
    let p := doneTo (holdsOf b) fun _ => true
    let share := fun w => (calibration e 2 (resource 2 ⟨2, testWord (loop b w) (marked (doneTo (loop b w) fun _ => true))⟩) : ℝ) /
      (calibration e 2 (resource 2 (whole 2).val) : ℝ)
    (∀ w, CtM m e C 2 (seatM m 2) ⟨2, testWord (loop b w) (marked (doneTo (loop b w) fun _ => true))⟩) ∧
      share swapRun = Complex.normSq (ampZero p) ∧ share crossRun = Complex.normSq (ampOne p) ∧ share swapRun + share crossRun = 1 := by
  intro p share
  have f := fun w => one_fixed_close m e C hC he one_le_two b w
  have h := weights_are_readings p
  have s0 : share swapRun = Complex.normSq (ampZero p) := (f swapRun).2.trans h.1
  have s1 : share crossRun = Complex.normSq (ampOne p) := (f crossRun).2.trans h.2
  refine ⟨fun w => (f w).1, s0, s1, ?_⟩
  rw [s0, s1, ampZero, ampOne]
  unfold phases
  cases p (0, false) <;> cases p (0, true) <;> cases p (1, false) <;> cases p (1, true) <;>
    simp [ph, Complex.normSq_apply] <;> norm_num

/-- **3. Why a crossing leaves the weights alone, and a turn does not.** Put before either question, the crossing changes
neither: it goes through them. A quarter turn takes the first question to another. -/
theorem the_crossing_goes_through_both_questions :
    (ract crossRun)ᴴ * effect swapRun * ract crossRun = effect swapRun ∧
      (ract crossRun)ᴴ * effect crossRun * ract crossRun = effect crossRun ∧
      (ract turnRun)ᴴ * effect swapRun * ract turnRun ≠ effect swapRun := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [effect, swap_num, cross_num]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [effect, cross_num]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [effect, swap_num, turn_num] at h
    have := congrArg Complex.im (congrFun (congrFun h 0) 1)
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this

/-- **4. APF SEO's five rows, from two loops each:** the first output's bill and the second's, in units of `e`. -/
theorem five_rows :
    let same : Outs 2 := fun _ => false
    let row := fun l : List (RMove 2) => (Complex.normSq (ampZero (doneTo (holdsOf l) same)), Complex.normSq (ampOne (doneTo (holdsOf l) same)))
    row [] = (1, 0) ∧ row turnRun = (1 / 2, 1 / 2) ∧ row (turnRun ++ turnRun) = (0, 1) ∧
      row (crossRun ++ turnRun) = (1 / 2, 1 / 2) ∧ row (turnRun ++ (crossRun ++ turnRun)) = (1, 0) := by
  intro same row
  have s : phases same = ![1, 1] := by funext r; fin_cases r <;> simp [same, phases, ph]
  have v : ∀ l, phases (doneTo (holdsOf l) same) = ract l *ᵥ ![1, 1] := fun l => by rw [a_run_does_what_its_matrix_does, s]
  simp only [row, ampZero, ampOne, v, ract_app, cross_num, turn_num, show ract ([] : List (RMove 2)) = 1 from rfl]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (refine Prod.ext ?_ ?_ <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Complex.normSq_apply] <;> norm_num)

end APFSib.WhichOutput
