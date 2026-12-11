/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_a_round_order_has_far_single_steps
title: On whole spots ordered by the round cone, the spot five later, three along and four up has nothing between it and the start: it is a single step, on the cone, and seven hops long; so a round order on a grid is not an order of records handed on between neighbours
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_RoundCone (Spot and its order); Def_APFPaper6_OrderCone and
 Thm_APFPaper6_cone_from_the_order (pass 55: a single step is on the cone);
 Thm_APFPaper6_far_takes_records and Thm_APFPaper6_hop_cone_on_a_grid_is_not_round (pass 56: a record
 handed on between neighbours goes one hop a record; three-and-four is seven hops). Paper 6 v3.20, the
 manifold section ("gauge dynamics gives inter-locus connectivity (microcausality)"). Bombelli, Henson and
 Sorkin, arXiv gr-qc/0605006, abstract and conclusion as returned by a web search on 2026-11-19, the paper
 NOT read.
consumes_inputs: none. SUPPLIED: spots at whole numbers; the order "not earlier, and at least as late as
 far".
statement: (spot_le_iff) the order, spelled out. (three_four_five_bound) for whole x, y and t at least
 nothing with x squared and y squared at most t squared, three x and four y are at most five t.
 (nothing_is_between_the_start_and_five_three_four) a spot after the start and before (5; 3, 4) is one of
 the two. (five_three_four_is_a_single_step) so (5; 3, 4) covers the start.
 (and_it_is_on_the_cone) by pass 55 it is on the cone of the start.
 (a_round_order_has_a_single_step_seven_hops_long) and (3, 4) is not six hops or fewer from the start.
 (one_hop_each_way_is_outside_the_round_cone) one record later, one along and one up is not after the
 start; two later it is.
reading: pass 56 got the rate from one thing: a record is handed on only to a neighbour. A round cone on
 whole numbers breaks that. Its single steps, the ones with nothing between, reach as far as the whole
 pairs go. So on a grid one may have neighbours or a round cone and not both. One witness is typed; the
 general statement for every whole pair is not.
not_claimed: that spots are at whole numbers; the same for every whole pair (it needs the pair to share no
 factor; not typed); anything about arrangements that are not grids.
-/
import Definitions.Def_APFPaper6_RoundCone
import Definitions.Def_APFPaper6_OrderCone
import Definitions.Def_APFPaper6_JointRecordOrder
import Theorems.Thm_APFPaper6_cone_from_the_order
import Theorems.Thm_APFPaper6_hop_cone_on_a_grid_is_not_round
import Mathlib.Order.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.RoundCone

open APFPaper6.OrderCone APFPaper6.JointRecords

theorem spot_le_iff (a b : Spot) :
    a ≤ b ↔ 0 ≤ b.t - a.t ∧ (b.x - a.x) ^ 2 + (b.y - a.y) ^ 2 ≤ (b.t - a.t) ^ 2 :=
  Iff.rfl

theorem three_four_five_bound (x y t : ℤ) (ht : 0 ≤ t) (h : x ^ 2 + y ^ 2 ≤ t ^ 2) :
    3 * x + 4 * y ≤ 5 * t := by
  by_contra hcon
  have hlt : 5 * t < 3 * x + 4 * y := lt_of_not_ge hcon
  have h1 : (5 * t) ^ 2 < (3 * x + 4 * y) ^ 2 := by nlinarith
  have h2 : (3 * x + 4 * y) ^ 2 + (4 * x - 3 * y) ^ 2 = 25 * (x ^ 2 + y ^ 2) := by ring
  nlinarith [sq_nonneg (4 * x - 3 * y)]

theorem nothing_is_between_the_start_and_five_three_four (p : Spot)
    (h1 : (⟨0, 0, 0⟩ : Spot) ≤ p) (h2 : p ≤ (⟨5, 3, 4⟩ : Spot)) :
    p = ⟨0, 0, 0⟩ ∨ p = ⟨5, 3, 4⟩ := by
  rw [spot_le_iff] at h1 h2
  dsimp only at h1 h2
  obtain ⟨ht0, hA⟩ := h1
  obtain ⟨ht5, hB⟩ := h2
  simp only [sub_zero] at ht0 hA
  have b1 := three_four_five_bound p.x p.y p.t ht0 hA
  have b2 := three_four_five_bound (3 - p.x) (4 - p.y) (5 - p.t) ht5 hB
  have hs : 3 * p.x + 4 * p.y = 5 * p.t := by linarith
  have hs2 : (3 * p.x + 4 * p.y) ^ 2 = (5 * p.t) ^ 2 := by rw [hs]
  have hid : (3 * p.x + 4 * p.y) ^ 2 + (4 * p.x - 3 * p.y) ^ 2 = 25 * (p.x ^ 2 + p.y ^ 2) := by ring
  have hr : (4 * p.x - 3 * p.y) ^ 2 = 0 :=
    le_antisymm (by nlinarith) (sq_nonneg _)
  have hr' : 4 * p.x - 3 * p.y = 0 := by simpa using hr
  have hcases : (p.t = 0 ∧ p.x = 0 ∧ p.y = 0) ∨ (p.t = 5 ∧ p.x = 3 ∧ p.y = 4) := by omega
  rcases hcases with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · left
    ext <;> assumption
  · right
    ext <;> assumption

/-- Five later, three along and four up is a single step from the start. -/
theorem five_three_four_is_a_single_step : (⟨0, 0, 0⟩ : Spot) ⋖ (⟨5, 3, 4⟩ : Spot) := by
  have hle : (⟨0, 0, 0⟩ : Spot) ≤ (⟨5, 3, 4⟩ : Spot) := by
    rw [spot_le_iff]
    norm_num
  have hne : (⟨0, 0, 0⟩ : Spot) ≠ (⟨5, 3, 4⟩ : Spot) := by
    intro h
    have ht := congrArg Spot.t h
    norm_num at ht
  refine ⟨lt_of_le_of_ne hle hne, ?_⟩
  intro c hac hcb
  rcases nothing_is_between_the_start_and_five_three_four c hac.le hcb.le with h | h
  · rw [h] at hac
    exact lt_irrefl _ hac
  · rw [h] at hcb
    exact lt_irrefl _ hcb

theorem and_it_is_on_the_cone : OnCone (⟨0, 0, 0⟩ : Spot) (⟨5, 3, 4⟩ : Spot) :=
  onCone_of_covBy five_three_four_is_a_single_step

/-- A round order on a grid has a single step seven hops long. -/
theorem a_round_order_has_a_single_step_seven_hops_long :
    (⟨0, 0, 0⟩ : Spot) ⋖ (⟨5, 3, 4⟩ : Spot) ∧
      ¬ AtMostHops 6 (((0 : ℤ), (0 : ℤ)) : ℤ × ℤ) ((3 : ℤ), (4 : ℤ)) :=
  ⟨five_three_four_is_a_single_step, the_slant_is_seven_hops.2⟩

theorem one_hop_each_way_is_outside_the_round_cone :
    ¬ (⟨0, 0, 0⟩ : Spot) ≤ (⟨1, 1, 1⟩ : Spot) ∧ (⟨0, 0, 0⟩ : Spot) ≤ (⟨2, 1, 1⟩ : Spot) := by
  constructor
  · rw [spot_le_iff]
    norm_num
  · rw [spot_le_iff]
    norm_num

end APFPaper6.RoundCone
