/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_read_together_a_joints_record_is_the_pair_so_K1s_ruled_score_holds_the_corners_apart_forces_the_weight_makes_every_making_an_effect_and_is_faithful
title: Read together, a joint's record is the pair of its two records; then K1's ruled score, the cost of the records two states are both party to, holds the corners apart, forces the joint's score to twice eps times its weight, makes every making of either way an effect, and is faithful; and K1's table of pairs is the product of the two ways' tables
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 08:56 Pacific: "the two way product is a clue - lets solve the conlict before we
 move on", of call 34. Definitions: Def_APFSib_TheRecordOfAPairReadTogether.
status: Theorems about SUPPLIED data: K1's atomTable, the joint of two numbers (pairOf), the corners and the
 makings at one place, all as they stand. The conditions are named. Nothing is derived from the inputs.
statement: in words.
 1. K1's table on pairs of records, with the cost of a pair the product of the two costs, is the product of
    the two ways' tables (for any record spaces and marks).
 2. K1's table of the four corners read together, each pair costing eps + eps: twice eps on a corner with
    itself, nought between two different corners.
 3. The set reading and the pair reading agree on a corner with itself (twice eps) and on corners that share
    neither side (nought); they part only on corners that share one side: eps in the set reading, nought read
    together.
 4. The unit of a corner is the pair (pairOf) of the two ways' side units: the pairs of the author's ruling of
    2026-11-20.
 5. A score that agrees with K1 on pairs read together holds the corners apart and scores each corner's unit
    twice eps.
 6. With it symmetric and kept by the common quarter turn, it is twice eps times the sum of the products of
    the eight parts; on a joint with itself, twice eps times the weight.
 7. Then every making of either way is an effect (its own adjoint), and for eps above nought the score is
    faithful: every joint but nought scores above nought.
 8. The score of the pair of two numbers is twice eps times the product of their weights; with each way's
    score forced to eps times its weight, eps times the pair's score is twice the product of the two ways'
    scores.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here says a score is a probability.
-/
import Definitions.Def_APFSib_TheRecordOfAPairReadTogether
import Theorems.Thm_APFSib_on_a_joint_K1s_sum_at_the_corners_scores_a_product_state_nought_while_making_each_ways_makings_effects_forces_the_product_rule

set_option autoImplicit false

namespace APFSib.Score

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFSib.Links

theorem ind_and (b c : Bool) : APFPaper5.K1.ind (b && c) = APFPaper5.K1.ind b * APFPaper5.K1.ind c := by
  cases b <;> cases c <;> simp [APFPaper5.K1.ind]

/-- 1. K1's table on pairs of records, costs multiplying, is the product of the two ways' tables. -/
theorem k1s_table_on_pairs_is_the_product_of_the_two_tables_when_costs_multiply {ι1 ι2 W1 W2 : Type}
    [Fintype ι1] [Fintype ι2] [Fintype W1] [Fintype W2] (w1 : W1 → ℝ) (w2 : W2 → ℝ)
    (m1 : ι1 → W1 → Bool) (m2 : ι2 → W2 → Bool) (i i' : ι1 × ι2) :
    APFPaper5.K1.atomTable (fun a : W1 × W2 => w1 a.1 * w2 a.2) (pairMarks m1 m2) i i' =
      APFPaper5.K1.atomTable w1 m1 i.1 i'.1 * APFPaper5.K1.atomTable w2 m2 i.2 i'.2 := by
  unfold APFPaper5.K1.atomTable pairMarks
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun a1 _ => Finset.sum_congr rfl (fun a2 _ => ?_))
  rw [ind_and, ind_and]
  ring

/-- 2. K1's table of the four corners read together. -/
theorem k1s_score_of_two_corners_read_together (eps : ℝ) (c c' : Bool × Bool) :
    pairTable eps c c' = if c = c' then eps + eps else 0 := by
  rcases c with ⟨a, b⟩
  rcases c' with ⟨a', b'⟩
  cases a <;> cases b <;> cases a' <;> cases b' <;>
    simp [pairTable, APFPaper5.K1.atomTable, APFPaper5.K1.ind, pairMarks, sideMark, Fintype.sum_prod_type]

/-- 3. The two readings agree on a corner with itself and on corners sharing neither side, and part only on
corners sharing one side. -/
theorem the_set_reading_and_the_pair_reading_part_only_on_corners_sharing_one_side (eps : ℝ) :
    (pairTable eps (true, true) (true, true) =
        APFPaper5.K1.tableForm (fourTable eps) (cornerClass true true) (cornerClass true true)) ∧
      (pairTable eps (true, true) (false, false) =
        APFPaper5.K1.tableForm (fourTable eps) (cornerClass true true) (cornerClass false false)) ∧
      pairTable eps (true, true) (false, true) = 0 ∧
      APFPaper5.K1.tableForm (fourTable eps) (cornerClass true true) (cornerClass false true) = eps := by
  refine ⟨?_, ?_, ?_, (k1s_score_of_two_corners_adds_across_the_ways eps).1⟩
  · rw [k1s_score_of_two_corners_read_together, k1s_score_of_a_corners_records_is_twice_eps]
    simp only [if_true]
    ring
  · rw [k1s_score_of_two_corners_read_together, (k1s_score_of_two_corners_adds_across_the_ways eps).2.2]
    simp
  · rw [k1s_score_of_two_corners_read_together]
    simp

/-- 4. The unit of a corner is the pair of the two ways' side units. -/
theorem a_corners_unit_is_the_pair_of_two_side_units (c : Bool × Bool) :
    cornerUnit c = APFPaper6.TwoWays.pairOf (sideUnit c.1) (sideUnit c.2) := by
  rcases c with ⟨a, b⟩
  cases a <;> cases b <;>
    simp [cornerUnit, sideUnit, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul]

/-- 5. A score that agrees with K1 on pairs read together holds the corners apart and scores each unit
`2 * eps`. -/
theorem k1_on_pairs_holds_the_corners_apart (G : Fin 8 → Fin 8 → ℝ) (eps : ℝ) (hK : K1OnPairs8 G eps) :
    CornersApart8 G ∧ CornerUnits8 G (2 * eps) := by
  have u : ∀ c, form8 G (cornerUnit c) (cornerUnit c) = 2 * eps := fun c => by
    rw [hK.2 c, k1s_score_of_two_corners_read_together, if_pos rfl]
    ring
  refine ⟨?_, u (true, true), u (true, false), u (false, true), u (false, false)⟩
  intro c c' J J' h hJ hJ'
  rw [hK.1 c c' J J' h hJ hJ', k1s_score_of_two_corners_read_together, if_neg h]

/-- 6. With it symmetric and kept by the common quarter turn, the score is forced. -/
theorem with_k1_on_pairs_the_joints_score_is_forced (G : Fin 8 → Fin 8 → ℝ) (eps : ℝ) (hS : Symm8 G)
    (hJ : KeptByTheCommonQuarterTurn8 G) (hK : K1OnPairs8 G eps) :
    (∀ J J' : APFPaper6.TwoWays.Joint2, form8 G J J' = 2 * eps * ∑ i, coords8 J i * coords8 J' i) ∧
      ∀ J : APFPaper6.TwoWays.Joint2, form8 G J J = 2 * eps * (APFPaper6.TwoWays.jweight J : ℝ) := by
  obtain ⟨hA, hU⟩ := k1_on_pairs_holds_the_corners_apart G eps hK
  exact ⟨a_score_on_a_joint_with_the_product_rule_is_forced G (2 * eps) hS hJ hA hU,
    on_a_joint_with_itself_the_forced_score_is_c_times_its_weight G (2 * eps) hS hJ hA hU⟩

/-- 7. A score of this form makes every making of either way an effect. -/
theorem a_multiple_of_the_sum_of_products_makes_every_making_an_effect (G : Fin 8 → Fin 8 → ℝ) (c : ℝ)
    (h : ∀ J J' : APFPaper6.TwoWays.Joint2, form8 G J J' = c * ∑ i, coords8 J i * coords8 J' i) :
    MakingsAreEffects8 G := by
  intro s J J'
  refine ⟨?_, ?_⟩ <;> rw [h, h] <;> cases s <;>
    simp [coords8, Fin.sum_univ_eight, APFPaper6.TwoWays.gainFirst, APFPaper6.TwoWays.gainSecond, partOn]

theorem jweight_eq_zero (J : APFPaper6.TwoWays.Joint2) (h : APFPaper6.TwoWays.jweight J = 0) :
    J = (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) := by
  rcases J with ⟨⟨a, b, c, d⟩, ⟨e, f, g, k⟩⟩
  simp only [APFPaper6.TwoWays.jweight, weight] at h
  have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f, sq_nonneg g, sq_nonneg k]
  have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f, sq_nonneg g, sq_nonneg k]
  have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f, sq_nonneg g, sq_nonneg k]
  have hd : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f, sq_nonneg g, sq_nonneg k]
  have he : e = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f, sq_nonneg g, sq_nonneg k]
  have hf : f = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f, sq_nonneg g, sq_nonneg k]
  have hg : g = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f, sq_nonneg g, sq_nonneg k]
  have hk : k = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f, sq_nonneg g, sq_nonneg k]
  subst ha hb hc hd he hf hg hk
  rfl

/-- 7. Every making of either way is an effect, and for `eps` above nought the score is faithful. -/
theorem with_k1_on_pairs_every_making_is_an_effect_and_the_score_is_faithful (G : Fin 8 → Fin 8 → ℝ)
    (eps : ℝ) (hS : Symm8 G) (hJ : KeptByTheCommonQuarterTurn8 G) (hK : K1OnPairs8 G eps) :
    MakingsAreEffects8 G ∧
      (0 < eps → ∀ J : APFPaper6.TwoWays.Joint2, J ≠ (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) → 0 < form8 G J J) := by
  obtain ⟨hf, hw⟩ := with_k1_on_pairs_the_joints_score_is_forced G eps hS hJ hK
  refine ⟨a_multiple_of_the_sum_of_products_makes_every_making_an_effect G (2 * eps) hf, ?_⟩
  intro heps J hJ0
  rw [hw J]
  have h0 : 0 ≤ APFPaper6.TwoWays.jweight J := by
    simp only [APFPaper6.TwoWays.jweight, weight]; positivity
  have h1 : APFPaper6.TwoWays.jweight J ≠ 0 := fun h => hJ0 (jweight_eq_zero J h)
  have h2 : (0 : ℝ) < (APFPaper6.TwoWays.jweight J : ℝ) := by
    exact_mod_cast lt_of_le_of_ne h0 (Ne.symm h1)
  positivity

/-- 8. The score of the pair of two numbers is twice eps times the product of their weights, and eps times
it is twice the product of the two ways' forced scores. -/
theorem with_k1_on_pairs_the_score_of_a_pair_is_the_product (G4 : Fin 4 → Fin 4 → ℝ) (G8 : Fin 8 → Fin 8 → ℝ)
    (eps : ℝ) (hS4 : Symm4 G4) (hJ4 : KeptByTheQuarterTurn4 G4) (hA4 : ApartAsK1_4 G4)
    (hU4 : UnitsAsK1_4 G4 eps) (hS8 : Symm8 G8) (hJ8 : KeptByTheCommonQuarterTurn8 G8)
    (hK8 : K1OnPairs8 G8 eps) (a b : Num4) :
    form8 G8 (APFPaper6.TwoWays.pairOf a b) (APFPaper6.TwoWays.pairOf a b) =
        2 * eps * ((weight a : ℝ) * (weight b : ℝ)) ∧
      eps * form8 G8 (APFPaper6.TwoWays.pairOf a b) (APFPaper6.TwoWays.pairOf a b) =
        2 * (form4 G4 a a * form4 G4 b b) := by
  obtain ⟨-, hw⟩ := with_k1_on_pairs_the_joints_score_is_forced G8 eps hS8 hJ8 hK8
  have hp := the_weight_of_the_joint_of_two_numbers_is_the_product_of_their_weights a b
  refine ⟨?_, ?_⟩
  · rw [hw, hp]; push_cast; ring
  · rw [hw, hp, on_a_number_with_itself_the_forced_score_is_eps_times_the_weight G4 eps hS4 hJ4 hA4 hU4,
      on_a_number_with_itself_the_forced_score_is_eps_times_the_weight G4 eps hS4 hJ4 hA4 hU4]
    push_cast
    ring

end APFSib.Score
