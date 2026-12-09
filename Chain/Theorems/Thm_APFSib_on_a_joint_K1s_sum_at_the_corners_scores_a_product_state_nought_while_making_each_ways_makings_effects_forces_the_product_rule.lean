/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_on_a_joint_K1s_sum_at_the_corners_scores_a_product_state_nought_while_making_each_ways_makings_effects_forces_the_product_rule
title: On a joint of two ways, a score that agrees with K1's ruled score at the four corners scores a product state nought, so it is not faithful; a score for which each way's makings are effects holds the corners apart, so with the common quarter turn unseen it is forced to the joint's weight and the product rule follows; no score does both
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 08:41 Pacific: "proceed", to section 5 of
 NOTE_from_Sib_the_K2_hinge_typed_…_2026-11-27 (whether the product rule on a joint can be had from what is on
 file). Definitions: Def_APFSib_MakingsAsEffectsAndK1AtTheCornersOfAJoint.
status: Theorems about SUPPLIED data: a way's number and a joint of two ways at one place of the grid, the
 makings, the joint of two numbers (pairOf) and the weight, all as they stand. Nothing is derived from the
 inputs.
statement: in words.
 1. On a way's number, for a symmetric score: the makings are effects exactly when the score is nought between
    the two sides. So the hinge's condition (b) is the makings being effects.
 2. On a joint: if each way's makings are effects, the score is nought between any two different corners.
 3. On a joint: a score that agrees with K1's ruled score at the four corners scores nought the joint of two
    numbers each on both sides with opposite signs, a product state of weight four. So it is not faithful.
 4. For eps not nought, no score both makes each way's makings effects and agrees with K1 at the corners.
 5. The weight of the joint of two numbers is the product of their weights.
 6. With each way's makings as effects, the common quarter turn unseen and c at each corner's unit, the
    joint's score is c times its weight; with the way's score forced to eps times the weight, eps squared
    times the score of a product is c times the product of the two ways' scores. At c = eps squared this is
    the product rule.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here says a score is a probability.
-/
import Definitions.Def_APFSib_MakingsAsEffectsAndK1AtTheCornersOfAJoint
import Theorems.Thm_APFSib_K1s_score_carried_over_a_ways_number_is_forced_to_be_the_weight_and_adds_over_a_tests_outcomes_while_on_a_joint_K1_adds_where_the_weight_multiplies

set_option autoImplicit false

namespace APFSib.Score

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFSib.Links

theorem form4_zero_right (G : Fin 4 → Fin 4 → ℝ) (q : Num4) : form4 G q ⟨0, 0, 0, 0⟩ = 0 := by
  simp [form4, APFPaper5.K1.tableForm, coords4, Fin.sum_univ_four]

theorem form8_zero_right (G : Fin 8 → Fin 8 → ℝ) (J : APFPaper6.TwoWays.Joint2) :
    form8 G J (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) = 0 := by
  simp [form8, APFPaper5.K1.tableForm, coords8, Fin.sum_univ_eight]

theorem partOn_of_whollyOn (s : Bool) (q : Num4) (h : WhollyOn s q) : partOn s q = q := by
  cases s <;> cases q <;> simp only [WhollyOn] at h <;> obtain ⟨h1, h2⟩ := h <;> simp [partOn, h1, h2]

theorem partOn_of_whollyOn_other (s s' : Bool) (q : Num4) (hs : s ≠ s') (h : WhollyOn s' q) :
    partOn s q = ⟨0, 0, 0, 0⟩ := by
  cases s <;> cases s' <;> simp at hs <;> cases q <;> simp only [WhollyOn] at h <;> obtain ⟨h1, h2⟩ := h <;>
    simp [partOn, h1, h2]

/-- 1. On a way's number the makings are effects exactly when the score is nought between the sides. -/
theorem on_a_ways_number_the_makings_are_effects_exactly_when_the_sides_are_apart (G : Fin 4 → Fin 4 → ℝ)
    (hS : Symm4 G) : MakingsAreEffects4 G ↔ ApartAsK1_4 G := by
  constructor
  · intro h q q' hq hq'
    rw [← partOn_of_whollyOn true q hq, h true q q', partOn_of_whollyOn_other true false q' (by decide) hq',
      form4_zero_right]
  · intro hA s q q'
    have a02 := hA ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    have a03 := hA ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 1⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    have a12 := hA ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    have a13 := hA ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 1⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    simp [form4, APFPaper5.K1.tableForm, coords4, Fin.sum_univ_four] at a02 a03 a12 a13
    have z20 : G 2 0 = 0 := by rw [hS 2 0]; exact a02
    have z30 : G 3 0 = 0 := by rw [hS 3 0]; exact a03
    have z21 : G 2 1 = 0 := by rw [hS 2 1]; exact a12
    have z31 : G 3 1 = 0 := by rw [hS 3 1]; exact a13
    rw [form4_explicit, form4_explicit]
    cases s <;> simp only [partOn, Int.cast_zero, a02, a03, a12, a13, z20, z30, z21, z31] <;> ring

/-- 2. On a joint, if each way's makings are effects, different corners are apart. -/
theorem if_each_ways_makings_are_effects_different_corners_are_apart (G : Fin 8 → Fin 8 → ℝ)
    (hE : MakingsAreEffects8 G) : CornersApart8 G := by
  rintro ⟨c1, c2⟩ ⟨d1, d2⟩ ⟨A, B⟩ ⟨A', B'⟩ hne ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
  by_cases hc1 : c1 = d1
  · subst hc1
    have hc2 : c2 ≠ d2 := fun h => hne (by rw [h])
    have eJ : APFPaper6.TwoWays.gainSecond c2 (A, B) = (A, B) := by
      simp only [APFPaper6.TwoWays.gainSecond, partOn_of_whollyOn c2 A h2, partOn_of_whollyOn c2 B h3]
    have eJ' : APFPaper6.TwoWays.gainSecond c2 (A', B') = (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) := by
      simp only [APFPaper6.TwoWays.gainSecond, partOn_of_whollyOn_other c2 d2 A' hc2 h2',
        partOn_of_whollyOn_other c2 d2 B' hc2 h3']
    rw [← eJ, (hE c2 (A, B) (A', B')).2, eJ', form8_zero_right]
  · have eJ : APFPaper6.TwoWays.gainFirst c1 (A, B) = (A, B) := by
      cases c1 <;> simp at h1 <;> simp [APFPaper6.TwoWays.gainFirst, h1]
    have eJ' : APFPaper6.TwoWays.gainFirst c1 (A', B') = (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) := by
      cases c1 <;> cases d1 <;> simp at hc1 <;> simp at h1' <;> simp [APFPaper6.TwoWays.gainFirst, h1']
    rw [← eJ, (hE c1 (A, B) (A', B')).1, eJ', form8_zero_right]

/-- 3. A score that agrees with K1 at the corners scores a product state of weight four nought. -/
theorem a_score_that_agrees_with_k1_at_the_corners_scores_a_product_state_nought (G : Fin 8 → Fin 8 → ℝ)
    (eps : ℝ) (hK : AgreesWithK1AtTheCorners8 G eps) :
    form8 G (APFPaper6.TwoWays.pairOf ⟨1, 0, -1, 0⟩ ⟨1, 0, -1, 0⟩)
        (APFPaper6.TwoWays.pairOf ⟨1, 0, -1, 0⟩ ⟨1, 0, -1, 0⟩) = 0 ∧
      APFPaper6.TwoWays.jweight (APFPaper6.TwoWays.pairOf ⟨1, 0, -1, 0⟩ ⟨1, 0, -1, 0⟩) = 4 := by
  have k00 := hK (true, true) (true, true)
  have k01 := hK (true, true) (true, false)
  have k02 := hK (true, true) (false, true)
  have k03 := hK (true, true) (false, false)
  have k10 := hK (true, false) (true, true)
  have k11 := hK (true, false) (true, false)
  have k12 := hK (true, false) (false, true)
  have k13 := hK (true, false) (false, false)
  have k20 := hK (false, true) (true, true)
  have k21 := hK (false, true) (true, false)
  have k22 := hK (false, true) (false, true)
  have k23 := hK (false, true) (false, false)
  have k30 := hK (false, false) (true, true)
  have k31 := hK (false, false) (true, false)
  have k32 := hK (false, false) (false, true)
  have k33 := hK (false, false) (false, false)
  simp [form8, APFPaper5.K1.tableForm, coords8, Fin.sum_univ_eight, cornerUnit, fourTable, cornerClass,
    APFPaper5.K1.atomTable, APFPaper5.K1.ind, Fintype.sum_prod_type] at k00 k01 k02 k03 k10 k11 k12 k13 k20 k21 k22 k23 k30 k31 k32 k33
  constructor
  · simp [form8, APFPaper5.K1.tableForm, coords8, Fin.sum_univ_eight, APFPaper6.TwoWays.pairOf,
      APFPaper6.TwoWays.cmul]
    linarith
  · simp [APFPaper6.TwoWays.jweight, weight, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul]

/-- 4. For `eps` not nought, no score both makes each way's makings effects and agrees with K1 at the corners. -/
theorem no_score_both_makes_the_makings_effects_and_agrees_with_k1_at_the_corners (G : Fin 8 → Fin 8 → ℝ)
    (eps : ℝ) (heps : eps ≠ 0) : ¬ (MakingsAreEffects8 G ∧ AgreesWithK1AtTheCorners8 G eps) := by
  rintro ⟨hE, hK⟩
  have h0 := if_each_ways_makings_are_effects_different_corners_are_apart G hE (true, true) (false, true)
    (cornerUnit (true, true)) (cornerUnit (false, true)) (by decide)
    (by simp [WhollyAt, WhollyOn, cornerUnit]) (by simp [WhollyAt, WhollyOn, cornerUnit])
  have h1 := hK (true, true) (false, true)
  rw [h0] at h1
  simp [APFPaper5.K1.tableForm, fourTable, cornerClass, APFPaper5.K1.atomTable, APFPaper5.K1.ind,
    Fintype.sum_prod_type] at h1
  exact heps h1.symm

/-- 5. The weight of the joint of two numbers is the product of their weights. -/
theorem the_weight_of_the_joint_of_two_numbers_is_the_product_of_their_weights (a b : Num4) :
    APFPaper6.TwoWays.jweight (APFPaper6.TwoWays.pairOf a b) = weight a * weight b := by
  simp only [APFPaper6.TwoWays.jweight, weight, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul]
  ring

/-- 6. With each way's makings as effects, the joint's score is forced to its weight. -/
theorem with_each_ways_makings_as_effects_the_joints_score_is_forced (G : Fin 8 → Fin 8 → ℝ) (c : ℝ)
    (hS : Symm8 G) (hJ : KeptByTheCommonQuarterTurn8 G) (hE : MakingsAreEffects8 G) (hU : CornerUnits8 G c)
    (J : APFPaper6.TwoWays.Joint2) :
    form8 G J J = c * (APFPaper6.TwoWays.jweight J : ℝ) :=
  on_a_joint_with_itself_the_forced_score_is_c_times_its_weight G c hS hJ
    (if_each_ways_makings_are_effects_different_corners_are_apart G hE) hU J

/-- 6. The product rule follows: `eps ^ 2` times the score of a product is `c` times the product of the
two ways' scores. -/
theorem the_product_rule_follows (G4 : Fin 4 → Fin 4 → ℝ) (eps : ℝ) (G8 : Fin 8 → Fin 8 → ℝ) (c : ℝ)
    (hS4 : Symm4 G4) (hJ4 : KeptByTheQuarterTurn4 G4) (hE4 : MakingsAreEffects4 G4) (hU4 : UnitsAsK1_4 G4 eps)
    (hS8 : Symm8 G8) (hJ8 : KeptByTheCommonQuarterTurn8 G8) (hE8 : MakingsAreEffects8 G8)
    (hU8 : CornerUnits8 G8 c) (a b : Num4) :
    eps ^ 2 * form8 G8 (APFPaper6.TwoWays.pairOf a b) (APFPaper6.TwoWays.pairOf a b) =
      c * (form4 G4 a a * form4 G4 b b) := by
  have hA4 := (on_a_ways_number_the_makings_are_effects_exactly_when_the_sides_are_apart G4 hS4).1 hE4
  rw [with_each_ways_makings_as_effects_the_joints_score_is_forced G8 c hS8 hJ8 hE8 hU8,
    on_a_number_with_itself_the_forced_score_is_eps_times_the_weight G4 eps hS4 hJ4 hA4 hU4,
    on_a_number_with_itself_the_forced_score_is_eps_times_the_weight G4 eps hS4 hJ4 hA4 hU4,
    the_weight_of_the_joint_of_two_numbers_is_the_product_of_their_weights]
  push_cast
  ring

end APFSib.Score
