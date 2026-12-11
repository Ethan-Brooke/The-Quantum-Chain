/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_a_round_cone_inside_the_reach
title: On a square grid no quantity of the second degree is nothing exactly on the edge of what the hops can reach; the largest round cone that lies inside the reach has half the square of the hop rate; and the hop count has no second difference across a quarter of the grid
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_JointRecordOrder (AtMostHops); Def_APFPaper6_RoundCone (hopCount);
 Thm_APFPaper6_hop_cone_on_a_grid_is_not_round (pass 56). Paper 6 Supplement v2.26:923-943 (the correlation
 cost is a least cost over paths; a path between different configurations "must traverse at least one
 admissibility-gap crossing of cost" at least the floor; costs add along a path) and 955-962 (the metric
 is "the Hessian of" the cost "with respect to velocity"). Paper 9 v3.8:1906-1930 and its Technical
 Supplement v1.1:2091-2118 (read on the build machine 2026-11-19): with finite coordination throughput
 "tangent directions separate into causally admissible, null-boundary, and unreachable classes"; the
 signed comparison gate asks for a two-homogeneous function that "has null set equal to the boundary of
 the finite-coordination cone", and "If this Hessian is independent of v" it is a Lorentzian bilinear
 form; status of the Lorentzian comparison structure there: open or conditional. Supplement 541:
 "Weighted $\ell_1$ ledgers remain Finsler." FOUNDATION_INPUTS 2026-11-18.3, B06: "Epsilon
 is the unit of the occupant: each record it keeps costs epsilon" (quoted; not consumed). A standard
 bound for wave schemes on a square mesh (stable only up to one over root two of a mesh step a time
 step), from a returned web excerpt on 2026-11-19 (Stanford CCRMA pages; not read further).
consumes_inputs: none. SUPPLIED: a square grid; a round disc with a rational squared rate.
statement: (nothing_of_the_second_degree_vanishes_just_on_the_edge_of_the_diamond) a quantity of the second
 degree in a time and two places that is nothing at every point exactly t hops from the start at time t
 has all six of its numbers nothing. (a_round_disc_of_half_the_square_fits_the_diamond) a whole point whose squared distance, doubled,
 is at most n squared is at most n hops from the start. (no_faster_round_disc_fits) if every point of the
 slant inside the round disc of squared rate num over den is inside the diamond, then twice num is at
 most den. (the_hop_count_is_flat_across) in the quarter where both numbers are at least nothing, one
 more along and one more up count the same. (the_hop_count_has_no_second_difference_across) and one step
 either way across leaves the count where it was.
reading: Paper 9's signed gate asks two things of the cone: that it be the edge of what finite throughput
 can reach, and, on its quadratic branch, that a second-degree quantity vanish exactly there. On a square
 grid with hops the two cannot both hold. In one direction of space they can (passes 55 and 56: the
 interval is nothing exactly on the hops). So with two directions and a square grid either the cone is
 not the edge of the reach, or it is not quadratic, or the contexts are not so arranged. Next, if the
 cone of light is round and nothing passes outside what the hops can reach, its rate is at
 most 0.707 of a hop a record with two directions of space. (With three the same argument gives one over
 root three; not typed.) And a cost that is a count of crossings has nothing of the second order across
 a quarter of the grid, so the second derivative Paper 6's Supplement takes for its metric is degenerate
 for such a cost. A second-order quantity has to come from somewhere other than the least count.
not_claimed: that the cone of light is round at the grid; that it sits at the largest round rate; that
 Paper 6's cost is a count (its smooth regime H1 is what its proof names); three dimensions.
-/
import Definitions.Def_APFPaper6_JointRecordOrder
import Definitions.Def_APFPaper6_RoundCone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.Ways

open APFPaper6.JointRecords APFPaper6.RoundCone

/-- No quantity of the second degree is nothing exactly on the edge of the diamond cone. -/
theorem nothing_of_the_second_degree_vanishes_just_on_the_edge_of_the_diamond (a b c d e f : ℤ)
    (h : ∀ t x y : ℤ, AtMostHops t ((0 : ℤ), (0 : ℤ)) (x, y) →
      ¬ AtMostHops (t - 1) ((0 : ℤ), (0 : ℤ)) (x, y) →
      a * t ^ 2 + b * x ^ 2 + c * y ^ 2 + d * t * x + e * t * y + f * x * y = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have h1 := h 1 1 0 (by unfold AtMostHops; norm_num) (by unfold AtMostHops; norm_num)
  have h2 := h 1 (-1) 0 (by unfold AtMostHops; norm_num) (by unfold AtMostHops; norm_num)
  have h3 := h 1 0 1 (by unfold AtMostHops; norm_num) (by unfold AtMostHops; norm_num)
  have h4 := h 1 0 (-1) (by unfold AtMostHops; norm_num) (by unfold AtMostHops; norm_num)
  have h5 := h 2 1 1 (by unfold AtMostHops; norm_num) (by unfold AtMostHops; norm_num)
  have h6 := h 2 1 (-1) (by unfold AtMostHops; norm_num) (by unfold AtMostHops; norm_num)
  norm_num at h1 h2 h3 h4 h5 h6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The round disc with half the square of the hop rate lies inside the diamond. -/
theorem a_round_disc_of_half_the_square_fits_the_diamond (n x y : ℤ) (hn : 0 ≤ n)
    (h : 2 * (x ^ 2 + y ^ 2) ≤ n ^ 2) : AtMostHops n ((0 : ℤ), (0 : ℤ)) (x, y) := by
  unfold AtMostHops
  dsimp only
  have hp : (x + y) ^ 2 ≤ n ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have hm : (x - y) ^ 2 ≤ n ^ 2 := by nlinarith [sq_nonneg (x + y)]
  have key : ∀ z : ℤ, z ^ 2 ≤ n ^ 2 → z ≤ n := by
    intro z hz
    by_contra hcon
    have hlt : n < z := lt_of_not_ge hcon
    nlinarith
  have k1 := key (x + y) hp
  have k2 := key (x - y) hm
  have k3 := key (-(x + y)) (by nlinarith)
  have k4 := key (-(x - y)) (by nlinarith)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- No faster round disc lies inside the diamond. -/
theorem no_faster_round_disc_fits (num den : ℕ) (hnum : 0 < num)
    (hfit : ∀ m n : ℕ, den * (2 * m ^ 2) ≤ num * n ^ 2 → 2 * m ≤ n) : 2 * num ≤ den := by
  by_contra hcon
  obtain ⟨j, rfl⟩ : ∃ j, num = j + 1 := ⟨num - 1, by omega⟩
  have hden : den ≤ 2 * j + 1 := by omega
  have hid : (j + 1) * (4 * j + 3) ^ 2 = (2 * j + 1) * (2 * (2 * j + 2) ^ 2) + (j + 1) := by ring
  have hle : den * (2 * (2 * j + 2) ^ 2) ≤ (j + 1) * (4 * j + 3) ^ 2 := by
    have h1 : den * (2 * (2 * j + 2) ^ 2) ≤ (2 * j + 1) * (2 * (2 * j + 2) ^ 2) :=
      Nat.mul_le_mul_right _ hden
    omega
  have h := hfit (2 * j + 2) (4 * j + 3) hle
  omega

theorem the_hop_count_is_flat_across (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    hopCount (x + 1, y) = hopCount (x, y + 1) := by
  unfold hopCount
  dsimp only
  have h1 : (((x + 1).natAbs : ℕ) : ℤ) = x + 1 := Int.natAbs_of_nonneg (by linarith)
  have h2 : ((y.natAbs : ℕ) : ℤ) = y := Int.natAbs_of_nonneg hy
  have h3 : ((x.natAbs : ℕ) : ℤ) = x := Int.natAbs_of_nonneg hx
  have h4 : (((y + 1).natAbs : ℕ) : ℤ) = y + 1 := Int.natAbs_of_nonneg (by linarith)
  omega

theorem the_hop_count_has_no_second_difference_across (x y : ℤ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    hopCount (x + 1, y - 1) + hopCount (x - 1, y + 1) = 2 * hopCount (x, y) := by
  unfold hopCount
  dsimp only
  have h1 : (((x + 1).natAbs : ℕ) : ℤ) = x + 1 := Int.natAbs_of_nonneg (by linarith)
  have h2 : (((y - 1).natAbs : ℕ) : ℤ) = y - 1 := Int.natAbs_of_nonneg (by linarith)
  have h3 : (((x - 1).natAbs : ℕ) : ℤ) = x - 1 := Int.natAbs_of_nonneg (by linarith)
  have h4 : (((y + 1).natAbs : ℕ) : ℤ) = y + 1 := Int.natAbs_of_nonneg (by linarith)
  have h5 : ((x.natAbs : ℕ) : ℤ) = x := Int.natAbs_of_nonneg (by linarith)
  have h6 : ((y.natAbs : ℕ) : ℤ) = y := Int.natAbs_of_nonneg (by linarith)
  omega

end APFPaper6.Ways
