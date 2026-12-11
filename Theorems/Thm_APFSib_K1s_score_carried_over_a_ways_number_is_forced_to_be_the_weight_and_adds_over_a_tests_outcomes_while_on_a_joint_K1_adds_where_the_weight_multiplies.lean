/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_K1s_score_carried_over_a_ways_number_is_forced_to_be_the_weight_and_adds_over_a_tests_outcomes_while_on_a_joint_K1_adds_where_the_weight_multiplies
title: K1's score, carried as a symmetric bilinear form over a way's number at a place, is forced to be K1's score of a record times the weight, so it adds over a test's two outcomes and every making is order sound; on a joint of two ways K1's score adds across the ways where the weight multiplies them, and with the product rule in its place the joint's score is forced the same way
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 08:02 Pacific: "Proceed", to the hinge of
 NOTE_from_Sib_what_remains_for_K2_…_2026-11-27. Definitions: Def_APFSib_AScoreOnWhatIsHeldAtAPlaceAndWhatK1SaysOfIt.
status: Theorems about SUPPLIED data: a way's number and a joint of two ways at one place of the grid, the
 common quarter turn, the makings (partOn, gainFirst, gainSecond) and the weight, all as they stand. The
 hypotheses are named and not derived. Nothing is derived from the inputs.
statement: in words.
 1. K1's table of a way's two sides, each recorded apart at cost eps, is eps on each side and nought between.
 2. Forced on a way's number: a symmetric bilinear score that the common quarter turn keeps, that is nought
    between numbers wholly on opposite sides, and that gives the unit of each side K1's score eps of that
    side's record, is eps times the sum of the products of the four parts. On a number with itself it is eps
    times the weight.
 3. None of the conditions in 2 can be dropped: two scores meet all but one and are not the weight.
 4. So, with such a score, the two outcomes of a test add to the whole: the score of what a making of one
    side leaves plus that of the other is the score of the number; and for eps not below nought every making
    is order sound: its score lies between nought and the score of the number it acts on.
 5. On a joint of two ways K1 does not force it. K1's score of two corners that share one way's side is eps,
    not nought: it adds the two ways' overlaps, where the weight multiplies them. With the product rule in its
    place (nought between different corners, which is K4's composition and not K1's), a symmetric score kept
    by the common quarter turn and scoring c at each corner's unit is c times the sum of the products of the
    eight parts; on a joint with itself, c times the weight of the joint. Then each way's two makings add to
    the whole and each making is order sound.
 6. The score "runs or not" does not add: on a number with both sides open both makings run.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. The weight here is a score on supplied numbers; that it is a probability is not claimed.
-/
import Definitions.Def_APFSib_AScoreOnWhatIsHeldAtAPlaceAndWhatK1SaysOfIt
import Mathlib.Algebra.BigOperators.Fin
import Theorems.Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange

set_option autoImplicit false

namespace APFSib.Score

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFSib.Links

/-- 1. K1's table of a way's two sides, each recorded apart at cost `eps`. -/
theorem k1s_table_of_two_sides_recorded_apart (eps : ℝ) (s s' : Bool) :
    sideTable eps s s' = if s = s' then eps else 0 := by
  cases s <;> cases s' <;> simp [sideTable, APFPaper5.K1.atomTable, APFPaper5.K1.ind]

theorem form4_expand (G : Fin 4 → Fin 4 → ℝ) (q q' : Num4) :
    form4 G q q' = ∑ i, ∑ j, coords4 q i * G i j * coords4 q' j := rfl

/-- 2. Forced on a way's number. -/
theorem a_score_that_extends_k1_over_a_ways_number_is_forced (G : Fin 4 → Fin 4 → ℝ) (eps : ℝ)
    (hS : Symm4 G) (hJ : KeptByTheQuarterTurn4 G) (hA : ApartAsK1_4 G) (hU : UnitsAsK1_4 G eps) :
    ∀ q q' : Num4, form4 G q q' =
      eps * ((q.r : ℝ) * q'.r + (q.x : ℝ) * q'.x + (q.y : ℝ) * q'.y + (q.z : ℝ) * q'.z) := by
  have j00 := hJ ⟨1, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩
  have j01 := hJ ⟨1, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩
  have j22 := hJ ⟨0, 0, 1, 0⟩ ⟨0, 0, 1, 0⟩
  have j23 := hJ ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 1⟩
  have a02 := hA ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  have a03 := hA ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 1⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  have a12 := hA ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  have a13 := hA ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 1⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  obtain ⟨u0, u2⟩ := hU
  simp [form4, APFPaper5.K1.tableForm, coords4, Fin.sum_univ_four, iTurn_apply] at j00 j01 j22 j23 a02 a03 a12 a13 u0 u2
  have key : ∀ i j : Fin 4, G i j = if i = j then eps else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;>
      first
      | linarith
      | (have := hS 0 1; linarith) | (have := hS 2 3; linarith)
      | (have := hS 0 2; linarith) | (have := hS 0 3; linarith)
      | (have := hS 1 2; linarith) | (have := hS 1 3; linarith)
  intro q q'
  simp [form4, APFPaper5.K1.tableForm, key, coords4, Fin.sum_univ_four]
  ring

/-- 2. On a number with itself the forced score is `eps` times the weight. -/
theorem on_a_number_with_itself_the_forced_score_is_eps_times_the_weight (G : Fin 4 → Fin 4 → ℝ) (eps : ℝ)
    (hS : Symm4 G) (hJ : KeptByTheQuarterTurn4 G) (hA : ApartAsK1_4 G) (hU : UnitsAsK1_4 G eps) (q : Num4) :
    form4 G q q = eps * (weight q : ℝ) := by
  rw [a_score_that_extends_k1_over_a_ways_number_is_forced G eps hS hJ hA hU]
  simp only [weight]
  push_cast
  ring

theorem form4_explicit (G : Fin 4 → Fin 4 → ℝ) (q q' : Num4) : form4 G q q' =
    q.r * G 0 0 * q'.r + q.r * G 0 1 * q'.x + q.r * G 0 2 * q'.y + q.r * G 0 3 * q'.z +
    q.x * G 1 0 * q'.r + q.x * G 1 1 * q'.x + q.x * G 1 2 * q'.y + q.x * G 1 3 * q'.z +
    q.y * G 2 0 * q'.r + q.y * G 2 1 * q'.x + q.y * G 2 2 * q'.y + q.y * G 2 3 * q'.z +
    q.z * G 3 0 * q'.r + q.z * G 3 1 * q'.x + q.z * G 3 2 * q'.y + q.z * G 3 3 * q'.z := by
  simp [form4, APFPaper5.K1.tableForm, coords4, Fin.sum_univ_four]
  ring

/-- 3. Without the quarter turn the score is not forced. -/
theorem without_the_quarter_turn_the_score_is_not_forced :
    Symm4 gNoTurn ∧ ApartAsK1_4 gNoTurn ∧ UnitsAsK1_4 gNoTurn 2 ∧ ¬ KeptByTheQuarterTurn4 gNoTurn ∧
      form4 gNoTurn ⟨1, 1, 0, 0⟩ ⟨1, 1, 0, 0⟩ ≠ 2 * (weight ⟨1, 1, 0, 0⟩ : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · rintro q q' ⟨hy, hz⟩ ⟨hr, hx⟩
    simp only [form4_explicit, gNoTurn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hy, hz, hr, hx]
    push_cast
    ring
  · constructor <;> (simp only [form4_explicit, gNoTurn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; norm_num)
  · intro h
    have := h ⟨1, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩
    simp only [form4_explicit, gNoTurn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, iTurn_apply] at this
    norm_num at this
  · simp only [form4_explicit, gNoTurn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, weight]
    norm_num

/-- 3. Without nought between the sides the score is not forced. -/
theorem without_nought_between_the_sides_the_score_is_not_forced :
    Symm4 gNoApart ∧ KeptByTheQuarterTurn4 gNoApart ∧ UnitsAsK1_4 gNoApart 2 ∧ ¬ ApartAsK1_4 gNoApart ∧
      form4 gNoApart ⟨1, 0, 0, 1⟩ ⟨1, 0, 0, 1⟩ ≠ 2 * (weight ⟨1, 0, 0, 1⟩ : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro q q'
    simp only [form4_explicit, gNoApart, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, iTurn_apply]
    push_cast
    ring
  · constructor <;> (simp only [form4_explicit, gNoApart, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; norm_num)
  · intro h
    have := h ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 1⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    simp only [form4_explicit, gNoApart, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at this
    norm_num at this
  · simp only [form4_explicit, gNoApart, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, weight]
    norm_num

/-- 4. The two outcomes of a test add to the whole. -/
theorem with_the_forced_score_a_tests_two_outcomes_add_to_the_whole (G : Fin 4 → Fin 4 → ℝ) (eps : ℝ)
    (hS : Symm4 G) (hJ : KeptByTheQuarterTurn4 G) (hA : ApartAsK1_4 G) (hU : UnitsAsK1_4 G eps) (q : Num4) :
    form4 G (partOn true q) (partOn true q) + form4 G (partOn false q) (partOn false q) = form4 G q q := by
  have hf := a_score_that_extends_k1_over_a_ways_number_is_forced G eps hS hJ hA hU
  rw [hf, hf, hf]
  simp only [partOn]
  push_cast
  ring

/-- 4. Every making is order sound. -/
theorem with_the_forced_score_every_making_is_order_sound (G : Fin 4 → Fin 4 → ℝ) (eps : ℝ)
    (hS : Symm4 G) (hJ : KeptByTheQuarterTurn4 G) (hA : ApartAsK1_4 G) (hU : UnitsAsK1_4 G eps)
    (heps : 0 ≤ eps) (s : Bool) (q : Num4) :
    0 ≤ form4 G (partOn s q) (partOn s q) ∧ form4 G (partOn s q) (partOn s q) ≤ form4 G q q := by
  have hf := a_score_that_extends_k1_over_a_ways_number_is_forced G eps hS hJ hA hU
  rw [hf, hf]
  cases s <;> simp only [partOn] <;> push_cast <;> constructor
  · exact mul_nonneg heps (by nlinarith [mul_self_nonneg (q.r : ℝ), mul_self_nonneg (q.x : ℝ)])
  · apply mul_le_mul_of_nonneg_left _ heps; nlinarith [mul_self_nonneg (q.r : ℝ), mul_self_nonneg (q.x : ℝ)]
  · exact mul_nonneg heps (by nlinarith [mul_self_nonneg (q.y : ℝ), mul_self_nonneg (q.z : ℝ)])
  · apply mul_le_mul_of_nonneg_left _ heps; nlinarith [mul_self_nonneg (q.y : ℝ), mul_self_nonneg (q.z : ℝ)]

/-- 6. "Runs or not" does not add: on a number with both sides open, both makings run. -/
theorem runs_or_not_does_not_add_over_a_tests_outcomes :
    admits true ⟨1, 0, 1, 0⟩ + admits false ⟨1, 0, 1, 0⟩ = 2 := by
  have h1 : SideOpen true ⟨1, 0, 1, 0⟩ := Or.inl (by decide)
  have h2 : SideOpen false ⟨1, 0, 1, 0⟩ := Or.inl (by decide)
  simp only [admits, h1, h2, if_true]
  norm_num

/-- 7. K1's score of a corner's two records with themselves is twice the cost of one record. -/
theorem k1s_score_of_a_corners_records_is_twice_eps (eps : ℝ) (s t : Bool) :
    APFPaper5.K1.tableForm (fourTable eps) (cornerClass s t) (cornerClass s t) = 2 * eps := by
  cases s <;> cases t <;>
    simp [APFPaper5.K1.tableForm, fourTable, cornerClass, APFPaper5.K1.atomTable, APFPaper5.K1.ind,
      Fintype.sum_prod_type] <;> ring

theorem coords8_ofCoords8 (v : Fin 8 → ℤ) : coords8 (ofCoords8 v) = fun i => (v i : ℝ) := by
  funext i; fin_cases i <;> rfl

theorem form8_ofCoords8 (G : Fin 8 → Fin 8 → ℝ) (v w : Fin 8 → ℤ) :
    form8 G (ofCoords8 v) (ofCoords8 w) = ∑ i, ∑ j, (v i : ℝ) * G i j * (w j : ℝ) := by
  simp only [form8, APFPaper5.K1.tableForm, coords8_ofCoords8]

theorem form8_single (G : Fin 8 → Fin 8 → ℝ) (i j : Fin 8) :
    form8 G (ofCoords8 (Pi.single i 1)) (ofCoords8 (Pi.single j 1)) = G i j := by
  rw [form8_ofCoords8]
  simp [Pi.single_apply]

theorem jquarter_ofCoords8 (v : Fin 8 → ℤ) :
    APFPaper6.TwoWays.jquarter (ofCoords8 v) = ofCoords8 (quarterCoords v) := rfl

theorem wholly_at_its_corner (i : Fin 8) : WhollyAt (cornerOf i) (ofCoords8 (Pi.single i 1)) := by
  fin_cases i <;> simp [WhollyAt, WhollyOn, cornerOf, ofCoords8]

/-- 5. K1's ruled score adds across the two ways: corners sharing one way's side score `eps`, corners sharing
neither score nought. -/
theorem k1s_score_of_two_corners_adds_across_the_ways (eps : ℝ) :
    APFPaper5.K1.tableForm (fourTable eps) (cornerClass true true) (cornerClass false true) = eps ∧
      APFPaper5.K1.tableForm (fourTable eps) (cornerClass true true) (cornerClass true false) = eps ∧
      APFPaper5.K1.tableForm (fourTable eps) (cornerClass true true) (cornerClass false false) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [APFPaper5.K1.tableForm, fourTable, cornerClass, APFPaper5.K1.atomTable, APFPaper5.K1.ind,
      Fintype.sum_prod_type]

/-- 5. With the product rule in place of K1's sum, the score on a joint is forced. -/
theorem a_score_on_a_joint_with_the_product_rule_is_forced (G : Fin 8 → Fin 8 → ℝ) (c : ℝ)
    (hS : Symm8 G) (hJ : KeptByTheCommonQuarterTurn8 G) (hA : CornersApart8 G) (hU : CornerUnits8 G c) :
    ∀ J J' : APFPaper6.TwoWays.Joint2, form8 G J J' = c * ∑ i, coords8 J i * coords8 J' i := by
  have hx : ∀ i j : Fin 8, cornerOf i ≠ cornerOf j → G i j = 0 := by
    intro i j h
    have := hA (cornerOf i) (cornerOf j) _ _ h (wholly_at_its_corner i) (wholly_at_its_corner j)
    rwa [form8_single] at this
  have hq : ∀ i j : Fin 8, form8 G (ofCoords8 (quarterCoords (Pi.single i 1)))
      (ofCoords8 (quarterCoords (Pi.single j 1))) = G i j := by
    intro i j
    rw [← jquarter_ofCoords8, ← jquarter_ofCoords8, hJ, form8_single]
  have j00 := hq 0 0
  have j01 := hq 0 1
  have j22 := hq 2 2
  have j23 := hq 2 3
  have j44 := hq 4 4
  have j45 := hq 4 5
  have j66 := hq 6 6
  have j67 := hq 6 7
  simp [form8_ofCoords8, quarterCoords, Fin.sum_univ_eight] at j00 j01 j22 j23 j44 j45 j66 j67
  obtain ⟨u0, u2, u4, u6⟩ := hU
  simp [form8, APFPaper5.K1.tableForm, coords8, Fin.sum_univ_eight] at u0 u2 u4 u6
  have key : ∀ i j : Fin 8, G i j = if i = j then c else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;>
      first
      | exact hx _ _ (by decide)
      | linarith [hS 0 1, hS 2 3, hS 4 5, hS 6 7]
  intro J J'
  simp [form8, APFPaper5.K1.tableForm, key, coords8, Fin.sum_univ_eight]
  ring

/-- 5. On a joint with itself the forced score is `c` times the weight of the joint. -/
theorem on_a_joint_with_itself_the_forced_score_is_c_times_its_weight (G : Fin 8 → Fin 8 → ℝ) (c : ℝ)
    (hS : Symm8 G) (hJ : KeptByTheCommonQuarterTurn8 G) (hA : CornersApart8 G) (hU : CornerUnits8 G c)
    (J : APFPaper6.TwoWays.Joint2) :
    form8 G J J = c * (APFPaper6.TwoWays.jweight J : ℝ) := by
  rw [a_score_on_a_joint_with_the_product_rule_is_forced G c hS hJ hA hU]
  congr 1
  simp [coords8, Fin.sum_univ_eight, APFPaper6.TwoWays.jweight, weight]
  ring

/-- 5. Each way's two makings add to the whole, and each making is order sound. -/
theorem on_a_joint_each_ways_two_makings_add_to_the_whole_and_each_is_order_sound (G : Fin 8 → Fin 8 → ℝ)
    (c : ℝ) (hS : Symm8 G) (hJ : KeptByTheCommonQuarterTurn8 G) (hA : CornersApart8 G) (hU : CornerUnits8 G c)
    (hc : 0 ≤ c) (J : APFPaper6.TwoWays.Joint2) :
    (form8 G (APFPaper6.TwoWays.gainFirst true J) (APFPaper6.TwoWays.gainFirst true J) +
        form8 G (APFPaper6.TwoWays.gainFirst false J) (APFPaper6.TwoWays.gainFirst false J) = form8 G J J) ∧
      (form8 G (APFPaper6.TwoWays.gainSecond true J) (APFPaper6.TwoWays.gainSecond true J) +
        form8 G (APFPaper6.TwoWays.gainSecond false J) (APFPaper6.TwoWays.gainSecond false J) = form8 G J J) ∧
      (∀ s, 0 ≤ form8 G (APFPaper6.TwoWays.gainFirst s J) (APFPaper6.TwoWays.gainFirst s J) ∧
        form8 G (APFPaper6.TwoWays.gainFirst s J) (APFPaper6.TwoWays.gainFirst s J) ≤ form8 G J J) ∧
      (∀ s, 0 ≤ form8 G (APFPaper6.TwoWays.gainSecond s J) (APFPaper6.TwoWays.gainSecond s J) ∧
        form8 G (APFPaper6.TwoWays.gainSecond s J) (APFPaper6.TwoWays.gainSecond s J) ≤ form8 G J J) := by
  have hf := a_score_on_a_joint_with_the_product_rule_is_forced G c hS hJ hA hU
  have sq : ∀ a : ℝ, 0 ≤ a * a := fun a => mul_self_nonneg a
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hf, hf, hf]
    simp [coords8, Fin.sum_univ_eight, APFPaper6.TwoWays.gainFirst]
    ring
  · rw [hf, hf, hf]
    simp [coords8, Fin.sum_univ_eight, APFPaper6.TwoWays.gainSecond, partOn]
    ring
  · intro s
    rw [hf, hf]
    refine ⟨mul_nonneg hc ?_, mul_le_mul_of_nonneg_left ?_ hc⟩ <;> cases s <;>
      simp [coords8, Fin.sum_univ_eight, APFPaper6.TwoWays.gainFirst] <;>
      nlinarith [sq (J.1.r : ℝ), sq (J.1.x : ℝ), sq (J.1.y : ℝ), sq (J.1.z : ℝ), sq (J.2.r : ℝ), sq (J.2.x : ℝ),
        sq (J.2.y : ℝ), sq (J.2.z : ℝ)]
  · intro s
    rw [hf, hf]
    refine ⟨mul_nonneg hc ?_, mul_le_mul_of_nonneg_left ?_ hc⟩ <;> cases s <;>
      simp [coords8, Fin.sum_univ_eight, APFPaper6.TwoWays.gainSecond, partOn] <;>
      nlinarith [sq (J.1.r : ℝ), sq (J.1.x : ℝ), sq (J.1.y : ℝ), sq (J.1.z : ℝ), sq (J.2.r : ℝ), sq (J.2.x : ℝ),
        sq (J.2.y : ℝ), sq (J.2.z : ℝ)]

end APFSib.Score
