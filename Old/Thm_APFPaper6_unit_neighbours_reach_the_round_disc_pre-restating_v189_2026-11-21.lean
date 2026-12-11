/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_unit_neighbours_reach_the_round_disc
title: If a context's neighbours are the rational points one unit away, in whatever direction, then what is reached in n records lies in the round disc of n units, and the edge of the disc is reached along the row, along three-and-four, and along the direction of every pair of whole numbers
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_RoundCone (UnitStep); Def_APFPaper6_JointRecordOrder (ChainOf);
 Thm_APFPaper6_the_square_is_round_in_the_family. Bombelli, Henson and Sorkin, "Discreteness without
 symmetry breaking: a theorem" (arXiv gr-qc/0605006), abstract and conclusion as returned by a web search
 on 2026-11-19, the paper NOT read: no finite-valency graph can be tied to a sprinkling in keeping with
 Lorentz invariance.
consumes_inputs: none. SUPPLIED: contexts at rational points; a record hands on to any point one unit
 away.
statement: (one_more_unit_step) a point no more than N from the start, moved one unit, is no more than
 N + 1 from it. (unit_steps_stay_in_the_round_disc) n unit steps end at squared distance at most n
 squared. (reaches_along_a_unit_step) n steps along one unit direction reach n times it.
 (the_row_in_five, the_slant_in_five) both (5, 0) and (3, 4) are reached in five.
 (the_edge_is_reached_along_every_whole_pair) for whole numbers p and q, not both nothing, the point
 (p squared less q squared, twice p q) is reached in p squared and q squared records, and that is its
 distance. (a_unit_neighbour_for_every_whole_pair) a context has a neighbour one unit away in the
 direction of every such pair.
reading: this is one arrangement in which the cone is round, in the sense that the reach is inside the
 round disc and touches its edge in every direction a pair of whole numbers gives. Its price is that a
 context has neighbours without bound, and that they sit on ever finer grids. That agrees with the
 theorem cited above. It is a supplied arrangement, not a derived one.
not_claimed: that every point of the disc is reached, or reached to any closeness (not typed); that the
 neighbours of a context are the points one unit away; an order of records for this arrangement.
-/
import Definitions.Def_APFPaper6_RoundCone
import Definitions.Def_APFPaper6_JointRecordOrder
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.RoundCone

open APFPaper6.JointRecords

theorem one_more_unit_step (X Y s t N : ℚ) (hN : 0 ≤ N) (h : X ^ 2 + Y ^ 2 ≤ N ^ 2)
    (hu : s ^ 2 + t ^ 2 = 1) : (X + s) ^ 2 + (Y + t) ^ 2 ≤ (N + 1) ^ 2 := by
  have hc : X * s + Y * t ≤ N := by
    by_contra hcon
    have hlt : N < X * s + Y * t := lt_of_not_ge hcon
    have a1 : N ^ 2 < (X * s + Y * t) ^ 2 := by nlinarith
    have a2 : (X * s + Y * t) ^ 2 + (X * t - Y * s) ^ 2 = (X ^ 2 + Y ^ 2) * (s ^ 2 + t ^ 2) := by
      ring
    rw [hu, mul_one] at a2
    nlinarith [sq_nonneg (X * t - Y * s)]
  nlinarith

/-- What is reached in `n` records lies in the round disc of `n` units. -/
theorem unit_steps_stay_in_the_round_disc (n : ℕ) (a b : ℚ × ℚ) (h : ChainOf UnitStep n a b) :
    (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 ≤ (n : ℚ) ^ 2 := by
  induction h with
  | refl a => simp
  | @tail k e f g _ hstep ih =>
    have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    unfold UnitStep at hstep
    push_cast
    rcases hstep with hgf | hu
    · rw [hgf]
      nlinarith
    · have h1 := one_more_unit_step (f.1 - e.1) (f.2 - e.2) (g.1 - f.1) (g.2 - f.2) k hk ih hu
      have e1 : g.1 - e.1 = (f.1 - e.1) + (g.1 - f.1) := by ring
      have e2 : g.2 - e.2 = (f.2 - e.2) + (g.2 - f.2) := by ring
      rw [e1, e2]
      exact h1

theorem reaches_along_a_unit_step (u : ℚ × ℚ) (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (a : ℚ × ℚ) (n : ℕ) :
    ChainOf UnitStep n a (a.1 + (n : ℚ) * u.1, a.2 + (n : ℚ) * u.2) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact ChainOf.refl a
  | succ k ih =>
    refine ChainOf.tail ih (Or.inr ?_)
    dsimp only
    push_cast
    have e1 : a.1 + ((k : ℚ) + 1) * u.1 - (a.1 + (k : ℚ) * u.1) = u.1 := by ring
    have e2 : a.2 + ((k : ℚ) + 1) * u.2 - (a.2 + (k : ℚ) * u.2) = u.2 := by ring
    rw [e1, e2]
    exact hu

theorem the_row_in_five :
    ChainOf UnitStep 5 (((0 : ℚ), (0 : ℚ)) : ℚ × ℚ) ((5 : ℚ), (0 : ℚ)) := by
  have h := reaches_along_a_unit_step ((1 : ℚ), (0 : ℚ)) (by norm_num) ((0 : ℚ), (0 : ℚ)) 5
  norm_num at h
  exact h

theorem the_slant_in_five :
    ChainOf UnitStep 5 (((0 : ℚ), (0 : ℚ)) : ℚ × ℚ) ((3 : ℚ), (4 : ℚ)) := by
  have h := reaches_along_a_unit_step ((3 : ℚ) / 5, (4 : ℚ) / 5) (by norm_num) ((0 : ℚ), (0 : ℚ)) 5
  norm_num at h
  exact h

/-- A context has a neighbour one unit away in the direction of every pair of whole numbers. -/
theorem a_unit_neighbour_for_every_whole_pair (p q : ℕ) (hpq : 0 < p ^ 2 + q ^ 2) :
    UnitStep ((0 : ℚ), (0 : ℚ))
      ((((p : ℚ) ^ 2 - (q : ℚ) ^ 2) / ((p : ℚ) ^ 2 + (q : ℚ) ^ 2)),
        (2 * (p : ℚ) * (q : ℚ)) / ((p : ℚ) ^ 2 + (q : ℚ) ^ 2)) := by
  have hc : ((p : ℚ) ^ 2 + (q : ℚ) ^ 2) ≠ 0 := by
    have : (0 : ℚ) < (p : ℚ) ^ 2 + (q : ℚ) ^ 2 := by exact_mod_cast hpq
    exact ne_of_gt this
  right
  dsimp only
  field_simp
  ring

/-- The edge of the round disc is reached along the direction of every pair of whole numbers. -/
theorem the_edge_is_reached_along_every_whole_pair (p q : ℕ) (hpq : 0 < p ^ 2 + q ^ 2) :
    ChainOf UnitStep (p ^ 2 + q ^ 2) (((0 : ℚ), (0 : ℚ)) : ℚ × ℚ)
        ((p : ℚ) ^ 2 - (q : ℚ) ^ 2, 2 * (p : ℚ) * (q : ℚ)) ∧
      ((p : ℚ) ^ 2 - (q : ℚ) ^ 2) ^ 2 + (2 * (p : ℚ) * (q : ℚ)) ^ 2 =
        (((p ^ 2 + q ^ 2 : ℕ) : ℚ)) ^ 2 := by
  have hc : ((p : ℚ) ^ 2 + (q : ℚ) ^ 2) ≠ 0 := by
    have : (0 : ℚ) < (p : ℚ) ^ 2 + (q : ℚ) ^ 2 := by exact_mod_cast hpq
    exact ne_of_gt this
  constructor
  · have hu : ((((p : ℚ) ^ 2 - (q : ℚ) ^ 2) / ((p : ℚ) ^ 2 + (q : ℚ) ^ 2))) ^ 2 +
        ((2 * (p : ℚ) * (q : ℚ)) / ((p : ℚ) ^ 2 + (q : ℚ) ^ 2)) ^ 2 = 1 := by
      field_simp
      ring
    have h := reaches_along_a_unit_step
      ((((p : ℚ) ^ 2 - (q : ℚ) ^ 2) / ((p : ℚ) ^ 2 + (q : ℚ) ^ 2)),
        (2 * (p : ℚ) * (q : ℚ)) / ((p : ℚ) ^ 2 + (q : ℚ) ^ 2)) hu ((0 : ℚ), (0 : ℚ)) (p ^ 2 + q ^ 2)
    have e1 : (0 : ℚ) + ((p ^ 2 + q ^ 2 : ℕ) : ℚ) *
        (((p : ℚ) ^ 2 - (q : ℚ) ^ 2) / ((p : ℚ) ^ 2 + (q : ℚ) ^ 2)) = (p : ℚ) ^ 2 - (q : ℚ) ^ 2 := by
      push_cast
      field_simp
      ring
    have e2 : (0 : ℚ) + ((p ^ 2 + q ^ 2 : ℕ) : ℚ) *
        ((2 * (p : ℚ) * (q : ℚ)) / ((p : ℚ) ^ 2 + (q : ℚ) ^ 2)) = 2 * (p : ℚ) * (q : ℚ) := by
      push_cast
      field_simp
      ring
    dsimp only at h
    rw [e1, e2] at h
    exact h
  · push_cast
    ring

end APFPaper6.RoundCone
