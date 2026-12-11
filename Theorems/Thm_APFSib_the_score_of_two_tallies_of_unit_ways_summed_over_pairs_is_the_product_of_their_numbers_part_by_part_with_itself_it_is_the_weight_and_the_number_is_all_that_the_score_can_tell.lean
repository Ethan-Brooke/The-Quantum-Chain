/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_the_score_of_two_tallies_of_unit_ways_summed_over_pairs_is_the_product_of_their_numbers_part_by_part_with_itself_it_is_the_weight_and_the_number_is_all_that_the_score_can_tell
title: The score of two tallies of unit ways, summed over pairs, is the product of their numbers part by part;
 with itself it is the weight; and the number is all that the score can tell
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 17:20 Pacific: "this comes from spencer brown - is the connection formalized?";
 and 17:37: "Check the physics on your one question then let's proceed". Definitions: APFSib.UnitWays. The
 builder's reading of the modulators as a number (numOfOne, numOfTwo; his file of 2026-11-26). This seat's hinge of
 2026-11-27 and its iTurn_apply.
status: PROVED, of SUPPLIED definitions: a tally of unit ways at a place, and a score summed over pairs of
 ways. That a place holds a tally is not derived. Items 1 to 8 are of the overlap. Item 9 is of any table
 on pairs that meets four named conditions on unit ways alone.
statement: in words.
 1. (sum_uway, numT_r to numT_z) A sum over the eight unit ways, written out, and the four parts of a
    tally's number as tallies added and taken away.
 2. (the first of the main ones) The score of two tallies, the overlap summed over pairs of ways, is the sum
    of the products of the four parts of their numbers.
 3. So the score of a tally with itself is the weight of its number.
 4. Tallies with one number score alike against every tally; and tallies that score alike against every
    tally have one number. So the number is all that the score can tell of a tally.
 5. The numbers of tallies are those whose two parts on each heading add to an even number.
 6. A tally with every way knocked has the number turned by the common quarter turn (iTurn), and the knock
    keeps the score.
 7. A way tallied with its opposite has number nought, so it scores nought against every tally. With the
    agreement in the overlap's place it scores four with itself. Twice the agreement of two tallies is their
    score and twice the products of their counts of ways on each heading.
 8. On one heading the overlap of two ways is K1's overlap of their two outputs (overlapOn), and their
    agreement is K1's count of the outputs they read alike (agreeOn). One modulator read as a number
    (numOfOne) is the number of one unit way on the first heading, and two (numOfTwo) are the number of the
    tally of one way on each heading. And the hinge's forced score of two tallies' numbers is eps times
    their score.
 9. (the last two) Take any table on pairs of unit ways that a knock of both ways keeps and that crossing
    the second way turns over. On one heading it is known from two of its values. If it is also nought
    between headings, and is c on the first reading of each heading with itself, then summed over the pairs
    of a tally with itself it is half of c times the weight of the tally's number. The table is not asked
    to be symmetric.
note: What it shows. If a place holds a tally of ways, and a score is taken over pairs of ways, then the
 table that adds is not a further assumption: the score is bilinear in the tallies by how it is summed, it
 sees a tally only through its number, and under item 9's conditions it is the weight. What it does not show:
 that a place holds a tally. In the calculus of the mark two marks beside each other are one, and the bill
 counts a record once; a tally counts a way as often as it comes. That is the carrying, restated, and it stays
 a named gap. Item 9's condition that crossing a way turns the table over, so that a way and its opposite
 cancel, is asked and not derived. Nothing
 says a score or a share is a probability. No lane. No claim that the transfer is forced, that the carrier gap
 is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFSib_ATallyOfUnitWaysAtAPlaceEachTheModulatorsTwoOutputsOnAHeadingItsNumberTheOverlapOfTwoWaysAndTheScoreOfTwoTalliesSummedOverPairs
import Definitions.Def_APFPaper5_K1_AlignmentCount
import Theorems.Thm_APFSib_K1s_score_carried_over_a_ways_number_is_forced_to_be_the_weight_and_adds_over_a_tests_outcomes_while_on_a_joint_K1_adds_where_the_weight_multiplies

set_option autoImplicit false

open APFPaper6.TurnRule3 APFMark.Inside APFSib.UnitWays APFSib.Links APFSib.Score

namespace APFSib.TallyThm

/-- A sum over the eight unit ways, written out. -/
theorem sum_uway {α : Type} [AddCommMonoid α] (f : UWay → α) :
    ∑ w, f w = f (true, true, true) + (f (true, true, false) + (f (true, false, true) +
      (f (true, false, false) + (f (false, true, true) + (f (false, true, false) +
      (f (false, false, true) + f (false, false, false))))))) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, add_assoc]

theorem numT_r (n : Tally) : (numT n).r =
    n (true, false, false) + n (true, false, true) - n (true, true, false) - n (true, true, true) := by
  simp [numT, sum_uway, numU, signZ]
  ring

theorem numT_x (n : Tally) : (numT n).x =
    n (true, false, false) - n (true, false, true) + n (true, true, false) - n (true, true, true) := by
  simp [numT, sum_uway, numU, signZ]
  ring

theorem numT_y (n : Tally) : (numT n).y =
    n (false, false, false) + n (false, false, true) - n (false, true, false) - n (false, true, true) := by
  simp [numT, sum_uway, numU, signZ]
  ring

theorem numT_z (n : Tally) : (numT n).z =
    n (false, false, false) - n (false, false, true) + n (false, true, false) - n (false, true, true) := by
  simp [numT, sum_uway, numU, signZ]
  ring

/-- **The score of two tallies is the product of their numbers, part by part.** -/
theorem the_score_of_two_tallies_is_the_product_of_their_numbers_part_by_part (n n' : Tally) :
    scoreT n n' = (numT n).r * (numT n').r + (numT n).x * (numT n').x + (numT n).y * (numT n').y +
      (numT n).z * (numT n').z := by
  rw [numT_r, numT_x, numT_y, numT_z, numT_r, numT_x, numT_y, numT_z]
  simp [scoreT, sum_uway, overlapU, signZ]
  ring

/-- **The score of a tally with itself is the weight of its number.** -/
theorem the_score_of_a_tally_with_itself_is_the_weight_of_its_number (n : Tally) :
    scoreT n n = weight (numT n) := by
  rw [the_score_of_two_tallies_is_the_product_of_their_numbers_part_by_part]
  unfold weight
  ring

/-- **Tallies with one number score alike against every tally.** -/
theorem tallies_with_one_number_score_alike (n n' : Tally) (h : numT n = numT n') (m : Tally) :
    scoreT n m = scoreT n' m := by
  rw [the_score_of_two_tallies_is_the_product_of_their_numbers_part_by_part,
    the_score_of_two_tallies_is_the_product_of_their_numbers_part_by_part, h]

theorem numT_single (w : UWay) : numT (single w) = numU w := by
  obtain ⟨a, b, c⟩ := w
  ext <;> cases a <;> cases b <;> cases c <;> simp [numT, numU, signZ, single]

/-- **Tallies that score alike against every tally have one number.** -/
theorem tallies_that_score_alike_against_every_tally_have_one_number (n n' : Tally)
    (h : ∀ m, scoreT n m = scoreT n' m) : numT n = numT n' := by
  have e1 := h (single (true, false, false))
  have e2 := h (single (true, false, true))
  have e3 := h (single (false, false, false))
  have e4 := h (single (false, false, true))
  simp only [the_score_of_two_tallies_is_the_product_of_their_numbers_part_by_part, numT_single] at e1 e2 e3 e4
  simp [numU, signZ] at e1 e2 e3 e4
  ext <;> linarith

/-- **The number is all that the score can tell of a tally.** -/
theorem the_number_is_all_that_the_score_can_tell_of_a_tally (n n' : Tally) :
    numT n = numT n' ↔ ∀ m, scoreT n m = scoreT n' m :=
  ⟨fun h m => tallies_with_one_number_score_alike n n' h m,
    tallies_that_score_alike_against_every_tally_have_one_number n n'⟩

/-- **The numbers of tallies.** -/
theorem the_numbers_of_tallies_are_those_whose_two_parts_on_each_heading_add_to_an_even_number (q : Num4) :
    (∃ n : Tally, numT n = q) ↔ Even (q.r + q.x) ∧ Even (q.y + q.z) := by
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨⟨n (true, false, false) - n (true, true, true), ?_⟩,
      ⟨n (false, false, false) - n (false, true, true), ?_⟩⟩
    · rw [numT_r, numT_x]; ring
    · rw [numT_y, numT_z]; ring
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨fun w => if w = (true, false, false) then a else if w = (true, false, true) then q.r - a
      else if w = (false, false, false) then b else if w = (false, false, true) then q.y - b else 0, ?_⟩
    ext
    · rw [numT_r]; simp
    · rw [numT_x]; simp; linarith
    · rw [numT_y]; simp
    · rw [numT_z]; simp; linarith

/-- **A tally with every way knocked has its number turned by the common quarter turn.** -/
theorem the_number_of_a_tally_with_every_way_knocked_is_the_number_turned (n : Tally) :
    numT (knockT n) = iTurn (numT n) := by
  rw [iTurn_apply]
  ext <;> simp only [numT_r, numT_x, numT_y, numT_z, knockT, Bool.not_false, Bool.not_true] <;> ring

/-- **A knock of every way keeps the score.** -/
theorem a_knock_of_every_way_keeps_the_score (n n' : Tally) :
    scoreT (knockT n) (knockT n') = scoreT n n' := by
  rw [the_score_of_two_tallies_is_the_product_of_their_numbers_part_by_part,
    the_score_of_two_tallies_is_the_product_of_their_numbers_part_by_part,
    the_number_of_a_tally_with_every_way_knocked_is_the_number_turned,
    the_number_of_a_tally_with_every_way_knocked_is_the_number_turned, iTurn_apply, iTurn_apply]
  dsimp only
  ring

/-- **A way tallied with its opposite has number nought.** -/
theorem a_way_tallied_with_its_opposite_has_number_nought (w : UWay) :
    numT (fun v => single w v + single (oppU w) v) = ⟨0, 0, 0, 0⟩ := by
  obtain ⟨a, b, c⟩ := w
  ext <;> cases a <;> cases b <;> cases c <;> simp [numT, sum_uway, numU, signZ, single, oppU]

/-- **So it scores nought against every tally.** -/
theorem a_way_tallied_with_its_opposite_scores_nought_against_every_tally (w : UWay) (m : Tally) :
    scoreT (fun v => single w v + single (oppU w) v) m = 0 := by
  rw [the_score_of_two_tallies_is_the_product_of_their_numbers_part_by_part,
    a_way_tallied_with_its_opposite_has_number_nought]
  dsimp only
  ring

/-- **With the agreement in the overlap's place it scores four with itself.** -/
theorem with_the_agreement_a_way_tallied_with_its_opposite_scores_four_with_itself (w : UWay) :
    agreeT (fun v => single w v + single (oppU w) v) (fun v => single w v + single (oppU w) v) = 4 := by
  obtain ⟨a, b, c⟩ := w
  cases a <;> cases b <;> cases c <;> simp [agreeT, sum_uway, agreeU, single, oppU]

/-- **Twice the agreement is the score and twice the products of the counts.** -/
theorem twice_the_agreement_of_two_tallies_is_their_score_and_twice_the_products_of_their_counts
    (n n' : Tally) : 2 * agreeT n n' = scoreT n n' +
      2 * (countOn true n * countOn true n' + countOn false n * countOn false n') := by
  simp [agreeT, scoreT, countOn, sum_uway, agreeU, overlapU, signZ]
  ring

/-- **On one heading the overlap is K1's overlap of the two outputs.** -/
theorem on_one_heading_the_overlap_of_two_ways_is_K1s_overlap_of_their_two_outputs (h : Bool)
    (v w : Fin 2 → Bool) :
    (overlapU (h, v 0, v 1) (h, w 0, w 1) : ℝ) = APFPaper5.K1.overlapOn Finset.univ v w := by
  have e1 : APFPaper5.K1.overlapOn Finset.univ v w = APFPaper5.K1.side (v 0) * APFPaper5.K1.side (w 0) +
      APFPaper5.K1.side (v 1) * APFPaper5.K1.side (w 1) := by
    simp [APFPaper5.K1.overlapOn, Fin.sum_univ_two]
  rw [e1]
  generalize v 0 = a
  generalize v 1 = b
  generalize w 0 = a'
  generalize w 1 = b'
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [overlapU, signZ, APFPaper5.K1.side] <;> norm_num

/-- **On one heading the agreement is K1's count of the outputs read alike.** -/
theorem on_one_heading_the_agreement_of_two_ways_is_K1s_count_of_the_outputs_they_read_alike (h : Bool)
    (v w : Fin 2 → Bool) :
    (agreeU (h, v 0, v 1) (h, w 0, w 1) : ℝ) = APFPaper5.K1.agreeOn Finset.univ v w := by
  have e1 : APFPaper5.K1.agreeOn Finset.univ v w = (if v 0 = w 0 then (1 : ℝ) else 0) +
      (if v 1 = w 1 then (1 : ℝ) else 0) := by
    simp only [APFPaper5.K1.agreeOn, Fin.sum_univ_two]
  rw [e1]
  generalize v 0 = a
  generalize v 1 = b
  generalize w 0 = a'
  generalize w 1 = b'
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [agreeU] <;> norm_num

/-- **One modulator read as a number is the number of one unit way.** -/
theorem one_modulator_read_as_a_number_is_the_number_of_one_unit_way (z : St modulator) :
    numOfOne z = numU (true, (readsCell z).2 3, (readsCell z).2 7) := by
  simp [numOfOne, numU]

/-- **Two modulators read as a number are the number of the tally of one way on each heading.** -/
theorem two_modulators_read_as_a_number_are_the_number_of_the_tally_of_one_way_on_each_heading
    (z1 z2 : St modulator) :
    numOfTwo z1 z2 = numT (fun v => single (true, (readsCell z1).2 3, (readsCell z1).2 7) v +
      single (false, (readsCell z2).2 3, (readsCell z2).2 7) v) := by
  unfold numOfTwo
  generalize (readsCell z1).2 3 = a
  generalize (readsCell z1).2 7 = b
  generalize (readsCell z2).2 3 = c
  generalize (readsCell z2).2 7 = d
  ext <;> cases a <;> cases b <;> cases c <;> cases d <;> simp [numT, sum_uway, numU, signZ, single]

/-- **The hinge's forced score of two tallies' numbers is eps times their score.** -/
theorem the_hinges_forced_score_of_two_tallies_numbers_is_eps_times_their_score (G : Fin 4 → Fin 4 → ℝ)
    (eps : ℝ) (hS : Symm4 G) (hJ : KeptByTheQuarterTurn4 G) (hA : ApartAsK1_4 G) (hU : UnitsAsK1_4 G eps)
    (n n' : Tally) : form4 G (numT n) (numT n') = eps * (scoreT n n' : ℝ) := by
  rw [a_score_that_extends_k1_over_a_ways_number_is_forced G eps hS hJ hA hU,
    the_score_of_two_tallies_is_the_product_of_their_numbers_part_by_part]
  push_cast
  ring

/-- **On one heading, a table that a knock keeps and a crossing turns over is known from two values.** -/
theorem on_one_heading_a_table_that_a_knock_keeps_and_a_crossing_turns_over_is_known_from_two_values
    (g : UWay → UWay → ℝ) (hk : ∀ w w', g (knockU w) (knockU w') = g w w')
    (ho : ∀ w w', g w (oppU w') = -g w w') (h : Bool) :
    g (h, false, false) (h, true, true) = -g (h, false, false) (h, false, false) ∧
    g (h, false, false) (h, false, true) = -g (h, false, false) (h, true, false) ∧
    g (h, true, false) (h, true, false) = g (h, false, false) (h, false, false) ∧
    g (h, true, false) (h, true, true) = g (h, false, false) (h, true, false) ∧
    g (h, true, false) (h, false, true) = -g (h, false, false) (h, false, false) ∧
    g (h, true, false) (h, false, false) = -g (h, false, false) (h, true, false) ∧
    g (h, true, true) (h, true, true) = g (h, false, false) (h, false, false) ∧
    g (h, true, true) (h, false, true) = g (h, false, false) (h, true, false) ∧
    g (h, true, true) (h, false, false) = -g (h, false, false) (h, false, false) ∧
    g (h, true, true) (h, true, false) = -g (h, false, false) (h, true, false) ∧
    g (h, false, true) (h, false, true) = g (h, false, false) (h, false, false) ∧
    g (h, false, true) (h, false, false) = g (h, false, false) (h, true, false) ∧
    g (h, false, true) (h, true, false) = -g (h, false, false) (h, false, false) ∧
    g (h, false, true) (h, true, true) = -g (h, false, false) (h, true, false) := by
  have f1 : g (h, false, false) (h, true, true) = -g (h, false, false) (h, false, false) :=
    ho (h, false, false) (h, false, false)
  have f2 : g (h, false, false) (h, false, true) = -g (h, false, false) (h, true, false) :=
    ho (h, false, false) (h, true, false)
  have f3 : g (h, true, false) (h, true, false) = g (h, false, false) (h, false, false) :=
    hk (h, false, false) (h, false, false)
  have f4 : g (h, true, false) (h, true, true) = g (h, false, false) (h, true, false) :=
    hk (h, false, false) (h, true, false)
  have f5 : g (h, true, false) (h, false, true) = -g (h, false, false) (h, false, false) :=
    (ho (h, true, false) (h, true, false)).trans (congrArg Neg.neg f3)
  have f6 : g (h, true, false) (h, false, false) = -g (h, false, false) (h, true, false) :=
    (ho (h, true, false) (h, true, true)).trans (congrArg Neg.neg f4)
  have f7 : g (h, true, true) (h, true, true) = g (h, false, false) (h, false, false) :=
    (hk (h, true, false) (h, true, false)).trans f3
  have f8 : g (h, true, true) (h, false, true) = g (h, false, false) (h, true, false) :=
    (hk (h, true, false) (h, true, true)).trans f4
  have f9 : g (h, true, true) (h, false, false) = -g (h, false, false) (h, false, false) :=
    (ho (h, true, true) (h, true, true)).trans (congrArg Neg.neg f7)
  have f10 : g (h, true, true) (h, true, false) = -g (h, false, false) (h, true, false) :=
    (ho (h, true, true) (h, false, true)).trans (congrArg Neg.neg f8)
  have f11 : g (h, false, true) (h, false, true) = g (h, false, false) (h, false, false) :=
    (hk (h, true, true) (h, true, true)).trans f7
  have f12 : g (h, false, true) (h, false, false) = g (h, false, false) (h, true, false) :=
    (hk (h, true, true) (h, false, true)).trans f8
  have f13 : g (h, false, true) (h, true, false) = -g (h, false, false) (h, false, false) :=
    (ho (h, false, true) (h, false, true)).trans (congrArg Neg.neg f11)
  have f14 : g (h, false, true) (h, true, true) = -g (h, false, false) (h, true, false) :=
    (ho (h, false, true) (h, false, false)).trans (congrArg Neg.neg f12)
  exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩

/-- **Such a table, nought between headings and c on a reading with itself, gives half of c times the
weight.** -/
theorem a_table_on_pairs_of_ways_that_a_knock_keeps_and_a_crossing_turns_over_summed_over_a_tally_with_itself_is_half_of_c_times_the_weight
    (g : UWay → UWay → ℝ) (c : ℝ) (hz : ∀ w w', w.1 ≠ w'.1 → g w w' = 0)
    (hk : ∀ w w', g (knockU w) (knockU w') = g w w') (ho : ∀ w w', g w (oppU w') = -g w w')
    (hc : ∀ h, g (h, false, false) (h, false, false) = c) (n : Tally) :
    pairT g n n = c / 2 * (weight (numT n) : ℝ) := by
  have z1 : ∀ a b a' b', g (true, a, b) (false, a', b') = 0 := fun a b a' b' => hz _ _ (by simp)
  have z2 : ∀ a b a' b', g (false, a, b) (true, a', b') = 0 := fun a b a' b' => hz _ _ (by simp)
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14⟩ :=
    on_one_heading_a_table_that_a_knock_keeps_and_a_crossing_turns_over_is_known_from_two_values g hk ho true
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩ :=
    on_one_heading_a_table_that_a_knock_keeps_and_a_crossing_turns_over_is_known_from_two_values g hk ho false
  have ct := hc true
  have cf := hc false
  simp only [pairT, sum_uway, z1, z2, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, ct, cf, weight, numT_r, numT_x, numT_y,
    numT_z]
  push_cast
  ring

end APFSib.TallyThm
