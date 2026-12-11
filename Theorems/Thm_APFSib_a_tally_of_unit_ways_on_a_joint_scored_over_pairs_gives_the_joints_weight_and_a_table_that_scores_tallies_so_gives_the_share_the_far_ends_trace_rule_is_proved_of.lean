/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_a_tally_of_unit_ways_on_a_joint_scored_over_pairs_gives_the_joints_weight_and_a_table_that_scores_tallies_so_gives_the_share_the_far_ends_trace_rule_is_proved_of
title: A tally of unit ways on a joint, scored over pairs, gives the joint's weight; and a table that scores
 tallies so gives the share the far end's trace rule is proved of
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 18:30 Pacific: "Proceed", on this seat's line before it: "then type the tally on
 a joint so the share of rows 267 and 268 rests on the four readings". Definitions: APFSib.JointWays,
 APFSib.UnitWays, APFSib.ScoreShare. Row 270 (APFSib.TallyThm). Row 267 (APFSib.ScoreShareThm), whose proofs of
 the share are followed here with a weaker condition on the table. Row 266 (APFSib.CleanClosingThm). The hinge
 of 2026-11-27 (APFSib.Score) and row 28 of that day (k1_on_pairs_holds_the_corners_apart).
status: PROVED, of SUPPLIED definitions: a tally of unit ways on a joint and a table summed over pairs of ways.
 That a joint holds a tally is not derived. In items 6 to 8 the table on the joint's eight parts is given, as
 one that adds and scales; the tally fixes it only on the numbers of tallies.
statement: in words.
 1. (sum_jway, scoreJ_rows) A sum over the unit ways of a joint is the sums over its two rows. The score of two
    tallies on a joint is the sum of row 270's scores of their parts on each row.
 2. The score of two tallies on a joint is the sum of the products of the eight parts of their numbers. With
    itself it is the joint's weight.
 3. A tally on a joint with every way knocked has its number turned by the joint's common quarter turn.
 4. Take any table on pairs of unit ways on a joint that is nought between corners, that a knock of both ways
    keeps, that crossing the second way turns over, and that is c on the first reading of each corner with
    itself. Summed over the pairs of a tally with itself, it is c / 2 times the weight of the tally's number.
 5. (the_tally_of_halves_has_the_doubled_number) For any eight whole numbers there is a tally whose number has
    twice those numbers as its parts.
 6. A table on the eight parts whose two entries at each pair of places add to 2k on the diagonal and to nought
    off it scores a thing with itself k times its squared size. No symmetry is asked. So it scores four complex
    numbers with themselves k times their squared size, and a joint with itself k times its weight.
 7. With k not nought, the share such a table gives every effect of the joint on every mixture is the world's
    weight, with meetings read and with meetings held or read. So every sound representation gives it by the
    trace rule, and for the one world, where the carriers share a parity, the far end as ruled gives it.
 8. Let a table on the eight parts score the number of every tally with itself as item 4's table summed over
    the tally's pairs. Then its two entries at each pair of places add to c on the diagonal and to nought off
    it. So with c not nought items 6 and 7 hold of it with k = c / 2: its shares are the world's weights, and
    for the one world the far end as ruled gives them by the trace rule.
 9. Of two unit ways, one of each way of a joint, read as a product. The overlap of the products of two pairs
    is the product of the two overlaps less the product of the two areas. And two pairs with one product
    number score nought by the product of their overlaps alone, where each scores four with itself.
 10. Rows 267 and 268 without symmetry. A table that the common quarter turn keeps, that holds the corners
    apart and that is c at the corner units has its two entries adding to 2c on the diagonal and to nought off
    it. So with c not nought its shares are the world's weights, with meetings read and held. And for the one
    world the far end as ruled gives, by the trace rule, the shares of every table that the common quarter
    turn keeps and that agrees with K1 on pairs read together, with eps not nought. Symmetry is not asked.
note: What it shows. Rows 267 and 268 asked four conditions of a table on the whole span: symmetric, kept by the
 common quarter turn, corners apart, corner units. Under the reading that a joint holds a tally and the score
 is summed over pairs, these are replaced by four conditions on the readings at one corner, and symmetry is
 not asked. What it does not show. That a joint holds a tally. That the table adds and scales off the numbers
 of tallies: the instruments take a joint's number off them, and there the table is given, not derived. And
 item 9 shows a limit of the reading: if the unit ways of a joint are pairs, one of each way, a table that
 multiplies the two overlaps tells more than the joint's number; the part that is not symmetric, which drops
 out of one way's score with itself, is then needed. Nothing here says a score or a share is a probability.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ATallyOfUnitWaysOnAJointEachACornerAndTheModulatorsTwoOutputsItsNumberATableOnPairsSummedOverTwoTalliesAndTheProductOfTwoUnitWays
import Theorems.Thm_APFSib_the_score_of_two_tallies_of_unit_ways_summed_over_pairs_is_the_product_of_their_numbers_part_by_part_with_itself_it_is_the_weight_and_the_number_is_all_that_the_score_can_tell
import Theorems.Thm_APFSib_a_score_on_a_joint_that_meets_the_hinges_conditions_gives_every_effect_of_the_joint_the_share_that_the_far_ends_trace_rule_is_proved_of_with_meetings_read_and_held
import Theorems.Thm_APFSib_read_together_a_joints_record_is_the_pair_so_K1s_ruled_score_holds_the_corners_apart_forces_the_weight_makes_every_making_an_effect_and_is_faithful

set_option autoImplicit false

namespace APFSib.JointTallyThm

section Tallies

open APFPaper6.TurnRule3 APFMark.Inside APFSib.UnitWays APFSib.JointWays APFSib.TallyThm APFSib.Links

/-- A sum over the unit ways of a joint is the sums over its two rows. -/
theorem sum_jway {α : Type} [AddCommMonoid α] (f : JWay → α) :
    ∑ v, f v = ∑ w, f (true, w) + ∑ w, f (false, w) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]

theorem scoreJ_rows (n n' : JTally) :
    scoreJ n n' = scoreT (rowOf true n) (rowOf true n') + scoreT (rowOf false n) (rowOf false n') := by
  unfold scoreJ scoreT
  simp [sum_jway, overlapJ, rowOf]

/-- **The score of two tallies on a joint is the product of their numbers, part by part.** -/
theorem the_score_of_two_tallies_on_a_joint_is_the_product_of_their_numbers_part_by_part (n n' : JTally) :
    scoreJ n n' = (numJ n).1.r * (numJ n').1.r + (numJ n).1.x * (numJ n').1.x + (numJ n).1.y * (numJ n').1.y +
      (numJ n).1.z * (numJ n').1.z + (numJ n).2.r * (numJ n').2.r + (numJ n).2.x * (numJ n').2.x +
      (numJ n).2.y * (numJ n').2.y + (numJ n).2.z * (numJ n').2.z := by
  rw [scoreJ_rows, the_score_of_two_tallies_is_the_product_of_their_numbers_part_by_part,
    the_score_of_two_tallies_is_the_product_of_their_numbers_part_by_part]
  simp only [numJ]
  ring

/-- **The score of a tally on a joint with itself is the joint's weight.** -/
theorem the_score_of_a_tally_on_a_joint_with_itself_is_the_joints_weight (n : JTally) :
    scoreJ n n = APFPaper6.TwoWays.jweight (numJ n) := by
  rw [scoreJ_rows, the_score_of_a_tally_with_itself_is_the_weight_of_its_number,
    the_score_of_a_tally_with_itself_is_the_weight_of_its_number]
  rfl

/-- **A tally on a joint with every way knocked has its number turned by the common quarter turn.** -/
theorem the_number_of_a_tally_on_a_joint_with_every_way_knocked_is_the_number_turned_by_the_common_quarter_turn
    (n : JTally) : numJ (knockJ n) = APFPaper6.TwoWays.jquarter (numJ n) := by
  have e : ∀ b, rowOf b (knockJ n) = knockT (rowOf b n) := fun b => rfl
  refine Prod.ext ?_ ?_
  · show numT (rowOf true (knockJ n)) = APFPaper6.TwoWays.quarter (numT (rowOf true n))
    rw [e, the_number_of_a_tally_with_every_way_knocked_is_the_number_turned, iTurn_apply]
    rfl
  · show numT (rowOf false (knockJ n)) = APFPaper6.TwoWays.quarter (numT (rowOf false n))
    rw [e, the_number_of_a_tally_with_every_way_knocked_is_the_number_turned, iTurn_apply]
    rfl

theorem pairJ_rows (g : JWay → JWay → ℝ)
    (hz : ∀ v v' : JWay, (v.1 ≠ v'.1 ∨ v.2.1 ≠ v'.2.1) → g v v' = 0) (n n' : JTally) :
    pairJ g n n' = pairT (fun w w' => g (true, w) (true, w')) (rowOf true n) (rowOf true n') +
      pairT (fun w w' => g (false, w) (false, w')) (rowOf false n) (rowOf false n') := by
  have z1 : ∀ w w', g (true, w) (false, w') = 0 := fun w w' => hz _ _ (Or.inl (by simp))
  have z2 : ∀ w w', g (false, w) (true, w') = 0 := fun w w' => hz _ _ (Or.inl (by simp))
  unfold pairJ pairT
  simp only [sum_jway, rowOf, z1, z2, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]

/-- **A table on pairs of unit ways on a joint, nought between corners, that a knock keeps and a crossing turns
over, summed over a tally with itself, is c / 2 times the joint's weight.** -/
theorem a_table_on_pairs_of_ways_on_a_joint_that_a_knock_keeps_and_a_crossing_turns_over_summed_over_a_tally_with_itself_is_half_of_c_times_the_joints_weight
    (g : JWay → JWay → ℝ) (c : ℝ)
    (hz : ∀ v v' : JWay, (v.1 ≠ v'.1 ∨ v.2.1 ≠ v'.2.1) → g v v' = 0)
    (hk : ∀ v v' : JWay, g (v.1, knockU v.2) (v'.1, knockU v'.2) = g v v')
    (ho : ∀ v v' : JWay, g v (v'.1, oppU v'.2) = -g v v')
    (hc : ∀ b h, g (b, h, false, false) (b, h, false, false) = c) (n : JTally) :
    pairJ g n n = c / 2 * (APFPaper6.TwoWays.jweight (numJ n) : ℝ) := by
  rw [pairJ_rows g hz,
    a_table_on_pairs_of_ways_that_a_knock_keeps_and_a_crossing_turns_over_summed_over_a_tally_with_itself_is_half_of_c_times_the_weight
      (fun w w' => g (true, w) (true, w')) c (fun w w' h => hz _ _ (Or.inr h))
      (fun w w' => hk (true, w) (true, w')) (fun w w' => ho (true, w) (true, w')) (fun h => hc true h),
    a_table_on_pairs_of_ways_that_a_knock_keeps_and_a_crossing_turns_over_summed_over_a_tally_with_itself_is_half_of_c_times_the_weight
      (fun w w' => g (false, w) (false, w')) c (fun w w' h => hz _ _ (Or.inr h))
      (fun w w' => hk (false, w) (false, w')) (fun w w' => ho (false, w) (false, w')) (fun h => hc false h)]
  show c / 2 * ((weight (numT (rowOf true n)) : ℤ) : ℝ) + c / 2 * ((weight (numT (rowOf false n)) : ℤ) : ℝ) =
    c / 2 * ((weight (numT (rowOf true n)) + weight (numT (rowOf false n)) : ℤ) : ℝ)
  push_cast
  ring

/-- **For any eight whole numbers there is a tally whose number has twice those numbers as its parts.** -/
theorem the_tally_of_halves_has_the_doubled_number (u : Fin 8 → ℤ) :
    numJ (evenTally u) = APFSib.Score.ofCoords8 (fun i => 2 * u i) := by
  refine Prod.ext ?_ ?_
  · ext
    · show (numT (rowOf true (evenTally u))).r = 2 * u 0
      rw [numT_r]
      simp [rowOf, evenTally]
      ring
    · show (numT (rowOf true (evenTally u))).x = 2 * u 1
      rw [numT_x]
      simp [rowOf, evenTally]
      ring
    · show (numT (rowOf true (evenTally u))).y = 2 * u 2
      rw [numT_y]
      simp [rowOf, evenTally]
      ring
    · show (numT (rowOf true (evenTally u))).z = 2 * u 3
      rw [numT_z]
      simp [rowOf, evenTally]
      ring
  · ext
    · show (numT (rowOf false (evenTally u))).r = 2 * u 4
      rw [numT_r]
      simp [rowOf, evenTally]
      ring
    · show (numT (rowOf false (evenTally u))).x = 2 * u 5
      rw [numT_x]
      simp [rowOf, evenTally]
      ring
    · show (numT (rowOf false (evenTally u))).y = 2 * u 6
      rw [numT_y]
      simp [rowOf, evenTally]
      ring
    · show (numT (rowOf false (evenTally u))).z = 2 * u 7
      rw [numT_z]
      simp [rowOf, evenTally]
      ring

/-- **The overlap of the products of two pairs is the product of the overlaps less the product of the
areas.** -/
theorem the_overlap_of_the_products_of_two_pairs_of_ways_is_the_product_of_their_overlaps_less_the_product_of_their_areas
    (w1 w2 v1 v2 : UWay) (h1 : w1.1 = v1.1) (h2 : w2.1 = v2.1) :
    (prodNum w1 w2).1 * (prodNum v1 v2).1 + (prodNum w1 w2).2 * (prodNum v1 v2).2 =
      overlapU w1 v1 * overlapU w2 v2 - areaU w1 v1 * areaU w2 v2 := by
  simp only [prodNum, overlapU, areaU, if_pos h1, if_pos h2]
  ring

/-- **Two pairs of ways with one product number score nought by the product of their overlaps alone.** -/
theorem two_pairs_of_ways_with_one_product_number_score_nought_by_the_product_of_their_overlaps_alone :
    prodNum (true, false, false) (true, false, false) = prodNum (true, true, false) (true, false, true) ∧
    overlapU (true, false, false) (true, true, false) * overlapU (true, false, false) (true, false, true) = 0 ∧
    overlapU (true, false, false) (true, false, false) * overlapU (true, false, false) (true, false, false) = 4 ∧
    overlapU (true, false, false) (true, true, false) * overlapU (true, false, false) (true, false, true) -
      areaU (true, false, false) (true, true, false) * areaU (true, false, false) (true, false, true) = 4 := by
  decide

end Tallies

section Tables

open APFSib.Score APFSib.ScoreShare

theorem tableForm_single_single (G : Fin 8 → Fin 8 → ℝ) (i j : Fin 8) (x y : ℝ) :
    APFPaper5.K1.tableForm G (Pi.single i x) (Pi.single j y) = x * G i j * y := by
  unfold APFPaper5.K1.tableForm
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, Pi.single_eq_same]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Pi.single_eq_of_ne ha, zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem tableForm_add_add (G : Fin 8 → Fin 8 → ℝ) (a b : Fin 8 → ℝ) :
    APFPaper5.K1.tableForm G (a + b) (a + b) = APFPaper5.K1.tableForm G a a + APFPaper5.K1.tableForm G a b +
      APFPaper5.K1.tableForm G b a + APFPaper5.K1.tableForm G b b := by
  unfold APFPaper5.K1.tableForm
  simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem tableForm_ident (p : Fin 8 → ℝ) :
    APFPaper5.K1.tableForm (fun a b : Fin 8 => if a = b then (1 : ℝ) else 0) p p = ∑ i, p i * p i := by
  unfold APFPaper5.K1.tableForm
  dsimp only
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl, mul_one]
  · intro j _ hj
    rw [if_neg (fun (h : i = j) => hj h.symm), mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- **A table whose two entries at each pair of places add to 2k on the diagonal and to nought off it scores a
thing with itself k times its squared size.** No symmetry is asked. -/
theorem a_table_whose_two_entries_add_to_twice_k_on_the_diagonal_and_nought_off_it_scores_a_thing_with_itself_k_times_its_squared_size
    (G : Fin 8 → Fin 8 → ℝ) (k : ℝ) (hQ : ∀ i j, G i j + G j i = if i = j then 2 * k else 0)
    (p : Fin 8 → ℝ) : APFPaper5.K1.tableForm G p p = k * ∑ i, p i * p i := by
  have h2 : ∑ i, ∑ j, p i * G i j * p j = ∑ i, ∑ j, p i * G j i * p j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h3 : (∑ i, ∑ j, p i * G i j * p j) + ∑ i, ∑ j, p i * G j i * p j = 2 * (k * ∑ i, p i * p i) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · have h := hQ i i
      rw [if_pos rfl] at h
      linear_combination (p i * p i) * h
    · intro j _ hj
      have h := hQ i j
      rw [if_neg (fun (e : i = j) => hj e.symm)] at h
      linear_combination (p i * p j) * h
    · intro h
      exact absurd (Finset.mem_univ i) h
  unfold APFPaper5.K1.tableForm
  linarith

/-- **Such a table scores four complex numbers with themselves k times their squared size.** -/
theorem such_a_table_scores_four_complex_numbers_with_themselves_k_times_their_squared_size
    (G : Fin 8 → Fin 8 → ℝ) (k : ℝ) (hQ : ∀ i j, G i j + G j i = if i = j then 2 * k else 0)
    (u : Fin 2 × Fin 2 → ℂ) : scoreC G u u = k * ∑ a : Fin 2 × Fin 2, Complex.normSq (u a) := by
  unfold scoreC
  rw [a_table_whose_two_entries_add_to_twice_k_on_the_diagonal_and_nought_off_it_scores_a_thing_with_itself_k_times_its_squared_size
    G k hQ]
  congr 1
  rw [Fin.sum_univ_eight, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  show (u (0, 0)).re * (u (0, 0)).re + (u (0, 0)).im * (u (0, 0)).im + (u (0, 1)).re * (u (0, 1)).re +
      (u (0, 1)).im * (u (0, 1)).im + (u (1, 0)).re * (u (1, 0)).re + (u (1, 0)).im * (u (1, 0)).im +
      (u (1, 1)).re * (u (1, 1)).re + (u (1, 1)).im * (u (1, 1)).im = _
  ring

/-- **Such a table scores a joint with itself k times its weight.** -/
theorem such_a_table_scores_a_joint_with_itself_k_times_its_weight
    (G : Fin 8 → Fin 8 → ℝ) (k : ℝ) (hQ : ∀ i j, G i j + G j i = if i = j then 2 * k else 0)
    (J : APFPaper6.TwoWays.Joint2) : form8 G J J = k * (APFPaper6.TwoWays.jweight J : ℝ) := by
  unfold form8
  rw [a_table_whose_two_entries_add_to_twice_k_on_the_diagonal_and_nought_off_it_scores_a_thing_with_itself_k_times_its_squared_size
    G k hQ]
  congr 1
  simp [coords8, Fin.sum_univ_eight, APFPaper6.TwoWays.jweight, APFPaper6.TurnRule3.weight]
  ring

end Tables

section NoSymmetry

open APFSib.Score APFSib.ScoreShare

theorem form8_of_the_half_sum_of_a_table_and_its_turn_over (G : Fin 8 → Fin 8 → ℝ)
    (J J' : APFPaper6.TwoWays.Joint2) :
    form8 (fun i j => (G i j + G j i) / 2) J J' = (form8 G J J' + form8 G J' J) / 2 := by
  unfold form8 APFPaper5.K1.tableForm
  dsimp only
  have h : ∑ i, ∑ j, coords8 J' i * G i j * coords8 J j = ∑ i, ∑ j, coords8 J i * G j i * coords8 J' j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Without symmetry, the hinge's other three conditions make the two entries add to 2c on the diagonal and to
nought off it.** -/
theorem without_symmetry_the_hinges_other_three_conditions_make_the_two_entries_add_to_twice_c_on_the_diagonal_and_nought_off_it
    (G : Fin 8 → Fin 8 → ℝ) (c : ℝ) (hJ : KeptByTheCommonQuarterTurn8 G) (hA : CornersApart8 G)
    (hC : CornerUnits8 G c) (i j : Fin 8) : G i j + G j i = if i = j then 2 * c else 0 := by
  have hS' : Symm8 (fun i j => (G i j + G j i) / 2) := fun i j => by
    show (G i j + G j i) / 2 = (G j i + G i j) / 2
    ring
  have hJ' : KeptByTheCommonQuarterTurn8 (fun i j => (G i j + G j i) / 2) := by
    intro J J'
    rw [form8_of_the_half_sum_of_a_table_and_its_turn_over, form8_of_the_half_sum_of_a_table_and_its_turn_over,
      hJ J J', hJ J' J]
  have hA' : CornersApart8 (fun i j => (G i j + G j i) / 2) := by
    intro c1 c2 J J' hne h1 h2
    rw [form8_of_the_half_sum_of_a_table_and_its_turn_over, hA c1 c2 J J' hne h1 h2,
      hA c2 c1 J' J (Ne.symm hne) h2 h1]
    ring
  have hC' : CornerUnits8 (fun i j => (G i j + G j i) / 2) c := by
    obtain ⟨a1, a2, a3, a4⟩ := hC
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [form8_of_the_half_sum_of_a_table_and_its_turn_over, a1]
      ring
    · rw [form8_of_the_half_sum_of_a_table_and_its_turn_over, a2]
      ring
    · rw [form8_of_the_half_sum_of_a_table_and_its_turn_over, a3]
      ring
    · rw [form8_of_the_half_sum_of_a_table_and_its_turn_over, a4]
      ring
  have h : (G i j + G j i) / 2 = if i = j then c else 0 :=
    APFSib.ScoreShareThm.a_table_that_meets_the_hinges_conditions_is_c_on_the_diagonal_and_nought_off_it
      (fun i j => (G i j + G j i) / 2) c hS' hJ' hA' hC' i j
  by_cases hij : i = j
  · rw [if_pos hij] at h ⊢
    linarith
  · rw [if_neg hij] at h ⊢
    linarith

end NoSymmetry

section FromTallies

open APFSib.Score APFSib.ScoreShare APFSib.UnitWays APFSib.JointWays

/-- On whole numbers, a table that scores tallies as the pair sum is c / 2 times the squared size. -/
theorem on_whole_numbers_a_table_that_scores_tallies_as_the_pair_sum_is_half_of_c_times_the_squared_size
    (G : Fin 8 → Fin 8 → ℝ) (g : JWay → JWay → ℝ) (c : ℝ)
    (hz : ∀ v v' : JWay, (v.1 ≠ v'.1 ∨ v.2.1 ≠ v'.2.1) → g v v' = 0)
    (hk : ∀ v v' : JWay, g (v.1, knockU v.2) (v'.1, knockU v'.2) = g v v')
    (ho : ∀ v v' : JWay, g v (v'.1, oppU v'.2) = -g v v')
    (hc : ∀ b h, g (b, h, false, false) (b, h, false, false) = c)
    (hG : ∀ n : JTally, form8 G (numJ n) (numJ n) = pairJ g n n) (u : Fin 8 → ℤ) :
    APFPaper5.K1.tableForm G (fun i => (u i : ℝ)) (fun i => (u i : ℝ)) =
      c / 2 * APFPaper5.K1.tableForm (fun a b : Fin 8 => if a = b then (1 : ℝ) else 0)
        (fun i => (u i : ℝ)) (fun i => (u i : ℝ)) := by
  have h := hG (evenTally u)
  rw [a_table_on_pairs_of_ways_on_a_joint_that_a_knock_keeps_and_a_crossing_turns_over_summed_over_a_tally_with_itself_is_half_of_c_times_the_joints_weight
    g c hz hk ho hc, the_tally_of_halves_has_the_doubled_number, form8_ofCoords8] at h
  have hw : ((APFPaper6.TwoWays.jweight (ofCoords8 fun i => 2 * u i) : ℤ) : ℝ) =
      4 * ∑ i, (u i : ℝ) * (u i : ℝ) := by
    simp [APFPaper6.TwoWays.jweight, APFPaper6.TurnRule3.weight, ofCoords8, Fin.sum_univ_eight]
    ring
  have hl : (∑ i, ∑ j, ((2 * u i : ℤ) : ℝ) * G i j * ((2 * u j : ℤ) : ℝ)) =
      4 * ∑ i, ∑ j, (u i : ℝ) * G i j * (u j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [hw, hl] at h
  rw [tableForm_ident]
  unfold APFPaper5.K1.tableForm
  linarith

/-- **A table that scores tallies as the pair sum has its two entries at each pair of places adding to c on the
diagonal and to nought off it.** -/
theorem a_table_that_scores_tallies_as_the_pair_sum_has_its_two_entries_adding_to_c_on_the_diagonal_and_nought_off_it
    (G : Fin 8 → Fin 8 → ℝ) (g : JWay → JWay → ℝ) (c : ℝ)
    (hz : ∀ v v' : JWay, (v.1 ≠ v'.1 ∨ v.2.1 ≠ v'.2.1) → g v v' = 0)
    (hk : ∀ v v' : JWay, g (v.1, knockU v.2) (v'.1, knockU v'.2) = g v v')
    (ho : ∀ v v' : JWay, g v (v'.1, oppU v'.2) = -g v v')
    (hc : ∀ b h, g (b, h, false, false) (b, h, false, false) = c)
    (hG : ∀ n : JTally, form8 G (numJ n) (numJ n) = pairJ g n n) (i j : Fin 8) :
    G i j + G j i = if i = j then c else 0 := by
  have hI := on_whole_numbers_a_table_that_scores_tallies_as_the_pair_sum_is_half_of_c_times_the_squared_size
    G g c hz hk ho hc hG
  have e1 : ∀ a : Fin 8, (fun k => (((Pi.single a 1 : Fin 8 → ℤ) k : ℤ) : ℝ)) = Pi.single a (1 : ℝ) := by
    intro a
    funext k
    by_cases h : k = a
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_same, Int.cast_one]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, Int.cast_zero]
  have d : ∀ a : Fin 8, G a a = c / 2 := by
    intro a
    have h := hI (Pi.single a 1)
    rw [e1, tableForm_single_single, tableForm_single_single] at h
    simpa using h
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    have := d i
    linarith
  · rw [if_neg hij]
    have e2 : (fun k => (((Pi.single i 1 + Pi.single j 1 : Fin 8 → ℤ) k : ℤ) : ℝ)) =
        Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ) := by
      funext k
      rw [Pi.add_apply, Pi.add_apply, Int.cast_add]
      congr 1
      · exact congrFun (e1 i) k
      · exact congrFun (e1 j) k
    have h := hI (Pi.single i 1 + Pi.single j 1)
    rw [e2, tableForm_add_add, tableForm_add_add] at h
    simp only [tableForm_single_single] at h
    simp [hij, Ne.symm hij] at h
    have di := d i
    have dj := d j
    linarith

end FromTallies

section Shares

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.JointBridge APFSib.HoldWorld APFSib.JointFrag
  APFSib.JointFragH APFSib.Score APFSib.ScoreShare APFSib.UnitWays APFSib.JointWays

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {s0 : Fin 4 → S}

/-- **With meetings read, the share of such a table is the world's weight.** -/
theorem with_meetings_read_the_share_of_a_table_whose_two_entries_add_so_is_the_worlds_weight
    (G : Fin 8 → Fin 8 → ℝ) (k : ℝ) (hQ : ∀ i j, G i j + G j i = if i = j then 2 * k else 0) (hk : k ≠ 0)
    (σ : JMix) (x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool)) :
    scoreShare G σ x = APFSib.JointFrag.jointWeight σ x := by
  unfold scoreShare APFSib.JointFrag.jointWeight
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [such_a_table_scores_a_joint_with_itself_k_times_its_weight G k hQ]
  have hnum : (∑ q : Fin (leafNM x.1) × (Fin 2 × Fin 2), if x.2 q.1 then
        scoreC G (carrierK4 x.1 q *ᵥ APFSib.Place.toC (σ.2.1 i).2)
          (carrierK4 x.1 q *ᵥ APFSib.Place.toC (σ.2.1 i).2) else 0) =
      k * ∑ q : Fin (leafNM x.1) × (Fin 2 × Fin 2), if x.2 q.1 then
        ∑ a, Complex.normSq ((carrierK4 x.1 q *ᵥ APFSib.Place.toC (σ.2.1 i).2) a) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : x.2 q.1 = true
    · rw [if_pos hq, if_pos hq]
      exact such_a_table_scores_four_complex_numbers_with_themselves_k_times_their_squared_size G k hQ _
    · rw [if_neg hq, if_neg hq, mul_zero]
  rw [hnum, mul_div_mul_left _ _ hk]
  rfl

/-- **With meetings held or read, the share of such a table is the world's weight.** -/
theorem with_meetings_held_or_read_the_share_of_a_table_whose_two_entries_add_so_is_the_worlds_weight
    (G : Fin 8 → Fin 8 → ℝ) (k : ℝ) (hQ : ∀ i j, G i j + G j i = if i = j then 2 * k else 0) (hk : k ≠ 0)
    (σ : JMix) (x : Σ t : TreeM (JAct4H A meets) (jsem4H sem meets) s0, (Fin (leafNM t) → Bool)) :
    scoreShareH G σ x = jointWeightH σ x := by
  unfold scoreShareH jointWeightH
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [such_a_table_scores_a_joint_with_itself_k_times_its_weight G k hQ]
  have hnum : (∑ q : Fin (leafNM x.1) × (Fin 2 × Fin 2), if x.2 q.1 then
        scoreC G (carrierK4H x.1 q *ᵥ APFSib.Place.toC (σ.2.1 i).2)
          (carrierK4H x.1 q *ᵥ APFSib.Place.toC (σ.2.1 i).2) else 0) =
      k * ∑ q : Fin (leafNM x.1) × (Fin 2 × Fin 2), if x.2 q.1 then
        ∑ a, Complex.normSq ((carrierK4H x.1 q *ᵥ APFSib.Place.toC (σ.2.1 i).2) a) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : x.2 q.1 = true
    · rw [if_pos hq, if_pos hq]
      exact such_a_table_scores_four_complex_numbers_with_themselves_k_times_their_squared_size G k hQ _
    · rw [if_neg hq, if_neg hq, mul_zero]
  rw [hnum, mul_div_mul_left _ _ hk]
  rfl

/-- **Every sound representation of the joint fragment gives such a table's share by the trace rule.** -/
theorem every_sound_representation_of_the_joint_fragment_gives_the_share_of_a_table_whose_two_entries_add_so_by_the_trace_rule
    (G : Fin 8 → Fin 8 → ℝ) (k : ℝ) (hQ : ∀ i j, G i j + G j i = if i = j then 2 * k else 0) (hk : k ≠ 0)
    (R : APFTarget.SoundRep (jointFragment sem meets s0)) (σ : JMix)
    (x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool)) :
    scoreShare G σ x = (APFTarget.tr (R.ρ σ * R.e x)).re := by
  rw [with_meetings_read_the_share_of_a_table_whose_two_entries_add_so_is_the_worlds_weight G k hQ hk σ x]
  exact R.weight_trace σ x

/-- **Every sound representation of the held world's joint fragment gives such a table's share by the trace
rule.** -/
theorem every_sound_representation_of_the_held_worlds_joint_fragment_gives_the_share_of_a_table_whose_two_entries_add_so_by_the_trace_rule
    (G : Fin 8 → Fin 8 → ℝ) (k : ℝ) (hQ : ∀ i j, G i j + G j i = if i = j then 2 * k else 0) (hk : k ≠ 0)
    (R : APFTarget.SoundRep (jointFragmentH sem meets s0)) (σ : JMix)
    (x : Σ t : TreeM (JAct4H A meets) (jsem4H sem meets) s0, (Fin (leafNM t) → Bool)) :
    scoreShareH G σ x = (APFTarget.tr (R.ρ σ * R.e x)).re := by
  rw [with_meetings_held_or_read_the_share_of_a_table_whose_two_entries_add_so_is_the_worlds_weight
    G k hQ hk σ x]
  exact R.weight_trace σ x

/-- **With meetings read and with meetings held or read, the share of a table that scores tallies as the pair
sum is the world's weight.** -/
theorem the_share_of_a_table_that_scores_tallies_on_a_joint_as_the_pair_sum_is_the_worlds_weight_with_meetings_read_and_held
    (G : Fin 8 → Fin 8 → ℝ) (g : JWay → JWay → ℝ) (c : ℝ)
    (hz : ∀ v v' : JWay, (v.1 ≠ v'.1 ∨ v.2.1 ≠ v'.2.1) → g v v' = 0)
    (hk : ∀ v v' : JWay, g (v.1, knockU v.2) (v'.1, knockU v'.2) = g v v')
    (ho : ∀ v v' : JWay, g v (v'.1, oppU v'.2) = -g v v')
    (hc : ∀ b h, g (b, h, false, false) (b, h, false, false) = c)
    (hG : ∀ n : JTally, form8 G (numJ n) (numJ n) = pairJ g n n) (hc0 : c ≠ 0) (σ : JMix) :
    (∀ x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool),
      scoreShare G σ x = APFSib.JointFrag.jointWeight σ x) ∧
    (∀ x : Σ t : TreeM (JAct4H A meets) (jsem4H sem meets) s0, (Fin (leafNM t) → Bool),
      scoreShareH G σ x = jointWeightH σ x) := by
  have hQ : ∀ i j, G i j + G j i = if i = j then 2 * (c / 2) else 0 := by
    intro i j
    rw [a_table_that_scores_tallies_as_the_pair_sum_has_its_two_entries_adding_to_c_on_the_diagonal_and_nought_off_it
      G g c hz hk ho hc hG i j]
    split_ifs <;> ring
  exact ⟨fun x => with_meetings_read_the_share_of_a_table_whose_two_entries_add_so_is_the_worlds_weight
      G (c / 2) hQ (div_ne_zero hc0 two_ne_zero) σ x,
    fun x => with_meetings_held_or_read_the_share_of_a_table_whose_two_entries_add_so_is_the_worlds_weight
      G (c / 2) hQ (div_ne_zero hc0 two_ne_zero) σ x⟩

/-- **Without symmetry, the share of a score that meets the hinge's other three conditions is the world's
weight, with meetings read and with meetings held or read.** -/
theorem without_symmetry_the_share_of_a_score_that_meets_the_hinges_other_three_conditions_is_the_worlds_weight_with_meetings_read_and_held
    (G : Fin 8 → Fin 8 → ℝ) (c : ℝ) (hJ : KeptByTheCommonQuarterTurn8 G) (hA : CornersApart8 G)
    (hC : CornerUnits8 G c) (hc0 : c ≠ 0) (σ : JMix) :
    (∀ x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool),
      scoreShare G σ x = APFSib.JointFrag.jointWeight σ x) ∧
    (∀ x : Σ t : TreeM (JAct4H A meets) (jsem4H sem meets) s0, (Fin (leafNM t) → Bool),
      scoreShareH G σ x = jointWeightH σ x) :=
  ⟨fun x => with_meetings_read_the_share_of_a_table_whose_two_entries_add_so_is_the_worlds_weight G c
      (without_symmetry_the_hinges_other_three_conditions_make_the_two_entries_add_to_twice_c_on_the_diagonal_and_nought_off_it
        G c hJ hA hC) hc0 σ x,
    fun x => with_meetings_held_or_read_the_share_of_a_table_whose_two_entries_add_so_is_the_worlds_weight G c
      (without_symmetry_the_hinges_other_three_conditions_make_the_two_entries_add_to_twice_c_on_the_diagonal_and_nought_off_it
        G c hJ hA hC) hc0 σ x⟩

end Shares

section TheOneWorld

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.JointBridge APFSib.HoldWorld APFSib.JointFrag
  APFSib.JointFragH APFSib.Score APFSib.ScoreShare APFSib.UnitWays APFSib.JointWays
open APFOne.Parity APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
  APFSib.ResRetry APFSib.PrepProg APFSib.CZResource

/-- **For the one world, the far end as ruled gives the shares of every table whose two entries add so.** For
every sem whose four instruments are the one world's, at every s0 whose carriers share a parity, and every table
on the eight parts whose two entries at each pair of places add to 2k on the diagonal and to nought off it, with
`k` not nought: each joint fragment has a sound representation with ProcessRep, KSaturationClosure and
KProcessUnitary that gives the table's share of every effect on every mixture as the real part of the trace of
its state times its effect. -/
theorem for_the_one_world_where_the_carriers_share_a_parity_the_far_end_as_ruled_gives_the_shares_of_every_table_whose_two_entries_add_so
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (s0 : Fin 4 → Sit) (hs0 : par (s0 0).2.2 = par (s0 1).2.2)
    (G : Fin 8 → Fin 8 → ℝ) (k : ℝ) (hQ : ∀ i j, G i j + G j i = if i = j then 2 * k else 0) (hk0 : k ≠ 0) :
    (∃ R : APFTarget.SoundRep (jointFragment sem oneWorldMeets s0),
      APFTarget.ProcessRep R (jointProcs sem oneWorldMeets s0) ∧ APFTarget.KSaturationClosure R ∧
      APFTarget.KProcessUnitary R (jointProcs sem oneWorldMeets s0) ∧
      ∀ (σ : JMix) (x : Σ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s0,
          (Fin (leafNM t) → Bool)),
        scoreShare G σ x = (APFTarget.tr (R.ρ σ * R.e x)).re) ∧
    (∃ R : APFTarget.SoundRep (jointFragmentH sem oneWorldMeets s0),
      APFTarget.ProcessRep R (jointProcsH sem oneWorldMeets s0) ∧ APFTarget.KSaturationClosure R ∧
      APFTarget.KProcessUnitary R (jointProcsH sem oneWorldMeets s0) ∧
      ∀ (σ : JMix) (x : Σ t : TreeM (JAct4H (fun _ => Fin 4) oneWorldMeets) (jsem4H sem oneWorldMeets) s0,
          (Fin (leafNM t) → Bool)),
        scoreShareH G σ x = (APFTarget.tr (R.ρ σ * R.e x)).re) := by
  obtain ⟨⟨R, hP, hK, hV⟩, ⟨RH, hPH, hKH, hVH⟩⟩ :=
    APFSib.CleanClosingThm.for_the_one_world_where_the_carriers_share_a_parity_the_joint_meets_the_far_end_as_ruled_on_rank_four_from_the_joints_representation
      sem h0 h1 h2 h3 s0 hs0
  exact ⟨⟨R, hP, hK, hV, fun σ x =>
      every_sound_representation_of_the_joint_fragment_gives_the_share_of_a_table_whose_two_entries_add_so_by_the_trace_rule
        G k hQ hk0 R σ x⟩,
    ⟨RH, hPH, hKH, hVH, fun σ x =>
      every_sound_representation_of_the_held_worlds_joint_fragment_gives_the_share_of_a_table_whose_two_entries_add_so_by_the_trace_rule
        G k hQ hk0 RH σ x⟩⟩

/-- **For the one world, the far end as ruled gives the shares of every table that scores tallies on a joint as
the pair sum.** For every sem whose four instruments are the one world's, at every s0 whose carriers share a
parity, and every table on the eight parts that scores the number of every tally with itself as a table on pairs
of unit ways summed over the tally's pairs, where that table is nought between corners, is kept by a knock of
both ways, is turned over by crossing the second way, and is `c`, not nought, on the first reading of each corner
with itself: each joint fragment has a sound representation with ProcessRep, KSaturationClosure and
KProcessUnitary that gives the table's share of every effect on every mixture as the real part of the trace of
its state times its effect. -/
theorem for_the_one_world_where_the_carriers_share_a_parity_the_far_end_as_ruled_gives_the_shares_of_every_table_that_scores_tallies_on_a_joint_as_the_pair_sum
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (s0 : Fin 4 → Sit) (hs0 : par (s0 0).2.2 = par (s0 1).2.2)
    (G : Fin 8 → Fin 8 → ℝ) (g : JWay → JWay → ℝ) (c : ℝ)
    (hz : ∀ v v' : JWay, (v.1 ≠ v'.1 ∨ v.2.1 ≠ v'.2.1) → g v v' = 0)
    (hk : ∀ v v' : JWay, g (v.1, knockU v.2) (v'.1, knockU v'.2) = g v v')
    (ho : ∀ v v' : JWay, g v (v'.1, oppU v'.2) = -g v v')
    (hc : ∀ b h, g (b, h, false, false) (b, h, false, false) = c)
    (hG : ∀ n : JTally, form8 G (numJ n) (numJ n) = pairJ g n n) (hc0 : c ≠ 0) :
    (∃ R : APFTarget.SoundRep (jointFragment sem oneWorldMeets s0),
      APFTarget.ProcessRep R (jointProcs sem oneWorldMeets s0) ∧ APFTarget.KSaturationClosure R ∧
      APFTarget.KProcessUnitary R (jointProcs sem oneWorldMeets s0) ∧
      ∀ (σ : JMix) (x : Σ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s0,
          (Fin (leafNM t) → Bool)),
        scoreShare G σ x = (APFTarget.tr (R.ρ σ * R.e x)).re) ∧
    (∃ R : APFTarget.SoundRep (jointFragmentH sem oneWorldMeets s0),
      APFTarget.ProcessRep R (jointProcsH sem oneWorldMeets s0) ∧ APFTarget.KSaturationClosure R ∧
      APFTarget.KProcessUnitary R (jointProcsH sem oneWorldMeets s0) ∧
      ∀ (σ : JMix) (x : Σ t : TreeM (JAct4H (fun _ => Fin 4) oneWorldMeets) (jsem4H sem oneWorldMeets) s0,
          (Fin (leafNM t) → Bool)),
        scoreShareH G σ x = (APFTarget.tr (R.ρ σ * R.e x)).re) := by
  have hQ : ∀ i j, G i j + G j i = if i = j then 2 * (c / 2) else 0 := by
    intro i j
    rw [a_table_that_scores_tallies_as_the_pair_sum_has_its_two_entries_adding_to_c_on_the_diagonal_and_nought_off_it
      G g c hz hk ho hc hG i j]
    split_ifs <;> ring
  exact for_the_one_world_where_the_carriers_share_a_parity_the_far_end_as_ruled_gives_the_shares_of_every_table_whose_two_entries_add_so
    sem h0 h1 h2 h3 s0 hs0 G (c / 2) hQ (div_ne_zero hc0 two_ne_zero)

/-- **For the one world, the far end as ruled gives the shares of every table that the common quarter turn
keeps and that agrees with K1 on pairs read together, with no symmetry asked.** Row 268 without its first
condition. -/
theorem for_the_one_world_where_the_carriers_share_a_parity_the_far_end_as_ruled_gives_the_shares_of_every_score_that_agrees_with_k1_on_pairs_with_no_symmetry_asked
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (s0 : Fin 4 → Sit) (hs0 : par (s0 0).2.2 = par (s0 1).2.2)
    (G : Fin 8 → Fin 8 → ℝ) (eps : ℝ) (hJ : KeptByTheCommonQuarterTurn8 G) (hK : K1OnPairs8 G eps)
    (heps : eps ≠ 0) :
    (∃ R : APFTarget.SoundRep (jointFragment sem oneWorldMeets s0),
      APFTarget.ProcessRep R (jointProcs sem oneWorldMeets s0) ∧ APFTarget.KSaturationClosure R ∧
      APFTarget.KProcessUnitary R (jointProcs sem oneWorldMeets s0) ∧
      ∀ (σ : JMix) (x : Σ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s0,
          (Fin (leafNM t) → Bool)),
        scoreShare G σ x = (APFTarget.tr (R.ρ σ * R.e x)).re) ∧
    (∃ R : APFTarget.SoundRep (jointFragmentH sem oneWorldMeets s0),
      APFTarget.ProcessRep R (jointProcsH sem oneWorldMeets s0) ∧ APFTarget.KSaturationClosure R ∧
      APFTarget.KProcessUnitary R (jointProcsH sem oneWorldMeets s0) ∧
      ∀ (σ : JMix) (x : Σ t : TreeM (JAct4H (fun _ => Fin 4) oneWorldMeets) (jsem4H sem oneWorldMeets) s0,
          (Fin (leafNM t) → Bool)),
        scoreShareH G σ x = (APFTarget.tr (R.ρ σ * R.e x)).re) := by
  obtain ⟨hA, hC⟩ := k1_on_pairs_holds_the_corners_apart G eps hK
  exact for_the_one_world_where_the_carriers_share_a_parity_the_far_end_as_ruled_gives_the_shares_of_every_table_whose_two_entries_add_so
    sem h0 h1 h2 h3 s0 hs0 G (2 * eps)
    (without_symmetry_the_hinges_other_three_conditions_make_the_two_entries_add_to_twice_c_on_the_diagonal_and_nought_off_it
      G (2 * eps) hJ hA hC) (mul_ne_zero two_ne_zero heps)

end TheOneWorld

end APFSib.JointTallyThm
