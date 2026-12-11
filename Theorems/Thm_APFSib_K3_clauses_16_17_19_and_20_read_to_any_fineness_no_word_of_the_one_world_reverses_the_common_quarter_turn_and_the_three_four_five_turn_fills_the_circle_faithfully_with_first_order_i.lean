/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_K3_clauses_16_17_19_and_20_read_to_any_fineness_no_word_of_the_one_world_reverses_the_common_quarter_turn_and_the_three_four_five_turn_fills_the_circle_faithfully_with_first_order_i
title: K3's clauses 16, 17, 19 and 20, read to any fineness as the rulings of 2026-11-14, 11-18 and 11-26 have it. Clause 19: the common quarter turn of the whole field of the one world is one way's quarter turn at every place, with every link left, and every word of the one world carries it, so no word reverses it; at a place, no action of the one world reverses the quarter turn but the nought map. Clause 17: every count of the three-four-five turn is on the circle and the counts come near every point of it at any fineness. Clause 16: distinct counts are distinct turns, and there are counts as near the identity as any fineness, each a turn by a small positive angle t and to first order i times t. Clause 20: every map of the joint commutes with every common turn; a way's turn does not commute with a relative three-four-five turn
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 11:08 Pacific: "i told the builder to put it all in one world.
 proceed". This seat's PLAN of 11:08 for K3's continuous half (PLAN_from_Sib_K3s_continuous_half_…_2026-11-27). The
 rulings of 2026-11-14 12:47 and 13:00 HST (continuity read to any fineness, across larger and larger regions),
 2026-11-18 15:17 and 15:39 HST (finitely many held states, a continuum through finer contexts) and 2026-11-26
 (K3 re-typed to any fineness). Paper 5 Supplement v7.33, lines 59, 1745 to 1775 (trivial orientation monodromy;
 trajectory transport naturality, U_K(θ) f = f U_H(θ)) and 2295 to 2310. The builder's passes 237 and 244, this
 seat's file of 2026-11-26 on the three-four-five turn, used as they stand.
status: Every statement is about SUPPLIED data: the quarter-turn one world, its actions at a place under call 35,
 and the grid's three-four-five turn as a unit complex number. Nothing is derived from the inputs. That a count of
 the three-four-five turn is a run of the one world's grid is NOT typed here (the open link of 2026-11-26).
statement: in words.
 A. A quarter turn at every place leaves every link; either way turned a quarter at every place is the common
    quarter turn of every joint; the two ways' common quarter turns agree.
 B. Clause 19. Every word of the one world, run from the common quarter turn of a state, ends at the common
    quarter turn of where it ends from the state, and what can follow is unchanged. A map of the joint that both
    commutes with the quarter turn and turns it into three of it is nought; every map of the joint commutes with
    it; so no action at a place of the one world reverses it but the nought map.
 C. Clauses 17 and 16. Two points of the circle are no further apart than their angles. Every count of the
    three-four-five turn is on the circle, and some count comes near every point of the
    circle at any fineness. Distinct counts are distinct turns. For every fineness at most one there is a count that is the turn
    by a positive angle t below it, and no further than t squared from one plus i times t.
 D. Clause 20, as math. Every map of the joint commutes with every common turn, a complex multiple of the
    identity. A way's turn onto its next axis does not commute with the three-four-five turn of one part against
    the other.
 E. The clauses together.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K3, or any of its clauses, is discharged: these are finite readings of smooth
 clauses, and whether Paper 5's circle theorem can be fed by them is not checked.
-/
import Theorems.Thm_APFOne_under_call_35_K2s_clauses_4_6_8_10_and_12_at_a_place_of_the_one_world_and_the_word_with_a_making_partway_is_a_making_read_through_one_turn
import Theorems.Thm_APFOne_in_the_quarter_turn_one_world_a_way_turned_place_by_place_with_its_links_carries_every_word_at_even_links_it_is_the_one_world_and_the_sign_is_its_even_case
import Theorems.Thm_APFSib_the_three_four_five_turn_never_comes_back_so_its_counts_reach_every_relation_from_nought_to_one_to_any_fineness_in_whole_numbers
import Mathlib.Analysis.SpecialFunctions.Complex.Log

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.TwoWays Matrix Complex APFPaper1.Continuation APFOne.Quarter APFSib.Place

namespace APFSib.Orientation

/-! A. The common quarter turn of the whole field is a turn made place by place, with every link left. -/

theorem a_quarter_turn_at_every_place_leaves_every_link (L : LinksQ) : turnLinksAll (fun _ => 1) L = L := by
  funext k p
  simp [turnLinksAll, APFSib.Links.turnLinks]

theorem either_ways_quarter_turn_at_every_place_leaves_the_links (w : Bool) (L : LinksQ × LinksQ) :
    turnLinksOf w (fun _ => 1) L = L := by
  cases w <;> simp [turnLinksOf, a_quarter_turn_at_every_place_leaves_every_link]

theorem jointPow_one (J : Joint2) : APFSib.Links.jointPow 1 J = jquarter J := by
  have h : ∀ q : Num4, APFSib.Links.iPow 1 q = quarter q := fun q => by
    show APFSib.Links.iTurn q = quarter q
    exact (APFSib.Links.the_turn_by_the_one_worlds_unit_is_the_common_quarter_turn q).2
  simp [APFSib.Links.jointPow, h, jquarter]

theorem either_way_turned_a_quarter_at_every_place_is_the_common_quarter_turn_of_every_joint (w : Bool)
    (Ψ : APFPaper6.TwoWaysGrid.JField) : turnWay w (fun _ => 1) Ψ = fun p q => jquarter (Ψ p q) := by
  funext p q
  cases w
  · rw [turnWay_false]; exact jointPow_one _
  · rw [turnWay_true]; exact jointPow_one _

theorem the_two_ways_common_quarter_turns_agree {c : APFOne.Ctx} (x : StQ c) :
    gaugeQO true (fun _ => 1) x = gaugeQO false (fun _ => 1) x := by
  simp only [gaugeQO, gaugeQ, either_way_turned_a_quarter_at_every_place_is_the_common_quarter_turn_of_every_joint,
    either_ways_quarter_turn_at_every_place_leaves_the_links]

/-! B. Clause 19: no word of the one world reverses the common quarter turn. -/

theorem every_word_of_the_one_world_carries_the_common_quarter_turn {c d : APFOne.Ctx}
    (ws : Word APFOne.Fr c d) (x : StQ c) (z : StQ d) :
    Executes stepQO ws (gaugeQO true (fun _ => 1) x) z ↔
      ∃ y, z = gaugeQO true (fun _ => 1) y ∧ Executes stepQO ws x y :=
  a_word_of_the_quarter_turn_one_world_runs_after_a_turn_exactly_as_it_ran true _ ws x z

theorem what_can_follow_is_unchanged_by_the_common_quarter_turn (C : NNReal) (c : APFOne.Ctx) (x : StQ c)
    (W : WordFrom APFOne.Fr c) : InClassQO C c (gaugeQO true (fun _ => 1) x) W ↔ InClassQO C c x W :=
  what_can_follow_in_the_quarter_turn_one_world_is_unchanged_by_a_turn C true _ c x W

theorem a_map_that_commutes_with_the_quarter_turn_and_reverses_it_is_nought (M : Matrix Ix Ix ℂ)
    (h1 : Commute M quarterM) (h2 : M * quarterM = quarterM ^ 3 * M) : M = 0 := by
  have h3 : quarterM ^ 3 = -quarterM := by
    rw [pow_succ, pow_two, the_common_quarter_turn_squared_is_minus_one, neg_one_mul]
  have e : M * quarterM = -(M * quarterM) := by
    conv_lhs => rw [h2, h3, neg_mul, ← h1.eq]
  have e0 : M * quarterM = 0 := by
    have := congrArg (· + M * quarterM) e
    simp only [neg_add_cancel] at this
    have h2' : (2 : ℂ) • (M * quarterM) = 0 := by rw [two_smul]; exact this
    exact (smul_eq_zero.1 h2').resolve_left two_ne_zero
  have := congrArg (· * quarterM) e0
  simp only [zero_mul, mul_assoc, the_common_quarter_turn_squared_is_minus_one, mul_neg, mul_one] at this
  exact neg_eq_zero.1 this

theorem every_action_at_a_place_of_the_one_world_commutes_with_the_quarter_turn (M : Matrix Ix Ix ℂ) :
    Commute M quarterM := by
  show M * (I • 1) = (I • 1) * M
  rw [mul_smul_comm, mul_one, smul_mul_assoc, one_mul]

theorem no_action_at_a_place_of_the_one_world_reverses_the_quarter_turn (M : Matrix Ix Ix ℂ)
    (_hM : M ∈ APFOne.AtAPlace.atAPlaceReadByMakings) (h : M * quarterM = quarterM ^ 3 * M) : M = 0 :=
  a_map_that_commutes_with_the_quarter_turn_and_reverses_it_is_nought M
    (every_action_at_a_place_of_the_one_world_commutes_with_the_quarter_turn M) h

end APFSib.Orientation


open Complex APFSib.ThreeFourFive

namespace APFSib.Circle

/-! C. Clauses 17 and 16, to any fineness: the circle of the three-four-five turn. -/

theorem norm_exp_mul_I_sub_le (a b : ℝ) : ‖exp (a * I) - exp (b * I)‖ ≤ |a - b| := by
  have e : exp (a * I) - exp (b * I) = exp (b * I) * (exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; push_cast; ring_nf
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Clause 17 to any fineness: every count of the three-four-five turn is on the circle, and the counts come
near every point of it at any fineness. -/
theorem the_counts_of_the_three_four_five_turn_are_on_the_circle_and_come_near_every_point_at_any_fineness
    : (∀ m : ℤ, ‖z ^ m‖ = 1) ∧
      ∀ (phi eps : ℝ), 0 < eps → ∃ m : ℤ, ‖z ^ m - exp (phi * I)‖ < eps := by
  refine ⟨fun m => by rw [norm_zpow, norm_z, one_zpow], fun phi eps he => ?_⟩
  have hd := dense_addSubgroupClosure_pair_iff.2 the_angle_over_a_full_turn_is_irrational
  obtain ⟨y, hy1, hy2⟩ := Metric.dense_iff.1 hd phi eps he
  obtain ⟨m, n, hmn⟩ := AddSubgroup.mem_closure_pair.1 hy2
  refine ⟨m, ?_⟩
  have hz : z ^ m = exp (y * I) := by
    rw [z_zpow, ← hmn, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    rw [add_mul, Complex.exp_add,
      show ((n : ℂ) * (2 * (Real.pi : ℂ))) * I = (n : ℂ) * (2 * Real.pi * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hz]
  have hb : dist y phi < eps := Metric.mem_ball.1 hy1
  rw [Real.dist_eq] at hb
  exact lt_of_le_of_lt (norm_exp_mul_I_sub_le y phi) hb

/-- Clause 16, its faithful part: distinct counts are distinct turns. -/
theorem distinct_counts_of_the_three_four_five_turn_are_distinct_turns (m m' : ℤ) (h : z ^ m = z ^ m') :
    m = m' := by
  by_contra hne
  have hz0 : z ≠ 0 := by intro h0; have := norm_z; rw [h0, norm_zero] at this; exact zero_ne_one this
  have h1 : z ^ (m - m') = 1 := by rw [zpow_sub₀ hz0, h, div_self (zpow_ne_zero _ hz0)]
  rw [z_zpow, Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hk : ((m : ℝ) - m') ≠ 0 := by
    intro h0; apply hne; exact_mod_cast sub_eq_zero.1 h0
  have hre : ((m : ℝ) - m') * theta = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simp at this
    linarith
  apply the_angle_over_a_full_turn_is_irrational
  refine ⟨(n : ℚ) / ((m : ℚ) - m'), ?_⟩
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  push_cast
  rw [div_eq_div_iff hk hpi]
  linarith

/-- Clause 16, its first-order part: there are counts as near the identity as any fineness, none the identity,
each a turn by a small angle t, and to first order i times t. -/
theorem near_the_identity_the_counts_are_i_times_a_small_angle_to_first_order (eps : ℝ) (he : 0 < eps)
    (he1 : eps ≤ 1) :
    ∃ (m : ℤ) (t : ℝ), 0 < t ∧ t < eps ∧ z ^ m = exp (t * I) ∧ ‖z ^ m - 1 - t * I‖ ≤ t ^ 2 := by
  have hd := dense_addSubgroupClosure_pair_iff.2 the_angle_over_a_full_turn_is_irrational
  obtain ⟨y, hy1, hy2⟩ := Metric.dense_iff.1 hd (eps / 2) (eps / 2) (by linarith)
  obtain ⟨m, n, hmn⟩ := AddSubgroup.mem_closure_pair.1 hy2
  have hb : dist y (eps / 2) < eps / 2 := Metric.mem_ball.1 hy1
  rw [Real.dist_eq, abs_lt] at hb
  have hz : z ^ m = exp (y * I) := by
    rw [z_zpow, ← hmn, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    rw [add_mul, Complex.exp_add,
      show ((n : ℂ) * (2 * (Real.pi : ℂ))) * I = (n : ℂ) * (2 * Real.pi * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨m, y, by linarith, by linarith, hz, ?_⟩
  rw [hz]
  have hn : ‖(y : ℂ) * I‖ = y := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have := Complex.norm_exp_sub_one_sub_id_le (x := (y : ℂ) * I) (by rw [hn]; linarith)
  rw [hn] at this
  exact this

end APFSib.Circle

namespace APFSib.Circle
open APFSib.Place Matrix

/-! D. Clause 20, as math: for the common circle it holds; for a relative circle it fails. -/

/-- Clause 20, read for the common circle: every map of the joint commutes with every point of the circle
taken as a common turn of the joint, and so with every count of the three-four-five turn so taken. -/
theorem every_map_of_the_joint_commutes_with_every_common_turn (M : Matrix Ix Ix ℂ) (c : ℂ) :
    M * (c • (1 : Matrix Ix Ix ℂ)) = (c • (1 : Matrix Ix Ix ℂ)) * M := by
  rw [mul_smul_comm, mul_one, smul_mul_assoc, one_mul]

/-- Clause 20, read for a relative circle instead: it fails. A way's turn onto its next axis does not commute
with the three-four-five turn of one part against the other. -/
theorem a_ways_turn_does_not_commute_with_a_relative_three_four_five_turn :
    ¬ Commute relayM (Matrix.diagonal ![1, z]) := by
  intro h
  have e1 : (relayM * Matrix.diagonal ![1, z]) 0 1 = I * z := by
    rw [Matrix.mul_diagonal]; simp [relayM]
  have e2 : (Matrix.diagonal ![1, z] * relayM) 0 1 = I := by
    rw [Matrix.diagonal_mul]; simp [relayM]
  have h01 := congrFun (congrFun h.eq 0) 1
  rw [e1, e2] at h01
  have hz : z = 1 := mul_left_cancel₀ Complex.I_ne_zero (by rw [h01, mul_one])
  have := distinct_counts_of_the_three_four_five_turn_are_distinct_turns 1 0 (by rw [zpow_one, zpow_zero, hz])
  exact one_ne_zero this

end APFSib.Circle

namespace APFSib.Circle
open APFSib.Place APFSib.Orientation APFPaper1.Continuation APFOne.Quarter

/-! E. The four clauses together. -/

theorem k3s_clauses_16_17_19_and_20_read_to_any_fineness :
    (∀ {c d : APFOne.Ctx} (ws : Word APFOne.Fr c d) (x : StQ c) (y : StQ d),
      Executes stepQO ws (gaugeQO true (fun _ => 1) x) y ↔
        ∃ y', y = gaugeQO true (fun _ => 1) y' ∧ Executes stepQO ws x y') ∧
    (∀ M : Matrix Ix Ix ℂ, M ∈ APFOne.AtAPlace.atAPlaceReadByMakings → M * quarterM = quarterM ^ 3 * M → M = 0) ∧
    (∀ m : ℤ, ‖APFSib.ThreeFourFive.z ^ m‖ = 1) ∧
    (∀ (phi eps : ℝ), 0 < eps → ∃ m : ℤ, ‖APFSib.ThreeFourFive.z ^ m - Complex.exp (phi * Complex.I)‖ < eps) ∧
    (∀ m m' : ℤ, APFSib.ThreeFourFive.z ^ m = APFSib.ThreeFourFive.z ^ m' → m = m') ∧
    (∀ eps : ℝ, 0 < eps → eps ≤ 1 → ∃ (m : ℤ) (t : ℝ), 0 < t ∧ t < eps ∧
      APFSib.ThreeFourFive.z ^ m = Complex.exp (t * Complex.I) ∧
      ‖APFSib.ThreeFourFive.z ^ m - 1 - t * Complex.I‖ ≤ t ^ 2) ∧
    (∀ (M : Matrix Ix Ix ℂ) (c : ℂ), M * (c • (1 : Matrix Ix Ix ℂ)) = (c • (1 : Matrix Ix Ix ℂ)) * M) ∧
    ¬ Commute relayM (Matrix.diagonal ![1, APFSib.ThreeFourFive.z]) :=
  ⟨fun ws x y => every_word_of_the_one_world_carries_the_common_quarter_turn ws x y,
    no_action_at_a_place_of_the_one_world_reverses_the_quarter_turn,
    the_counts_of_the_three_four_five_turn_are_on_the_circle_and_come_near_every_point_at_any_fineness.1,
    the_counts_of_the_three_four_five_turn_are_on_the_circle_and_come_near_every_point_at_any_fineness.2,
    distinct_counts_of_the_three_four_five_turn_are_distinct_turns,
    near_the_identity_the_counts_are_i_times_a_small_angle_to_first_order,
    every_map_of_the_joint_commutes_with_every_common_turn,
    a_ways_turn_does_not_commute_with_a_relative_three_four_five_turn⟩

end APFSib.Circle
