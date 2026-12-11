/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_RoundCone
title: Data for asking what could give a round cone: the hop count of a square grid, the squared distance on whole and on rational points, the turn belonging to a pair of whole numbers, the three-four-five turn with its factor of five left in, a unit step between rational points, and whole spots ordered by "at least as late as far"
inputs_revision: 2026-11-18.3 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-19 05:54 HST: "Proceed", to this seat's "Next I would take the corner problem head
 on: what arrangement of contexts could give a round cone". Paper 0 v6.3.2:3476-3494, the metric-emergence
 ladder: stage 1 "discrete, finite"; stage 2 a germ that is "the refinement-limit of comparison cost per
 unit displacement" and "homogeneous"; stage 3 "no quadratic form is yet implied"; stage 4 "If --- and only
 if --- the squared germ satisfies the parallelogram identity". Thm_APFPaper6_hop_cone_on_a_grid_is_not_round
 (pass 56). The codebank's irrational gate (`apf/irrational_gate_holonomy.py`, read 2026-11-14 for pass 43;
 the other seat's note of 2026-11-19 reports it as two exchanges at the 3-4-5 angle; not re-read today).
standing: SUPPLIED. Bare data. It meets no declared form and is not derived from the eight.
statement: hopCount v is the number of steps along rows and columns to v. sqLen and sqLenQ are the squared
 distance of a whole and of a rational point. pairTurn p q is the turn of rational points whose numbers are
 p squared less q squared, twice p q, over p squared and q squared. turn345 is the turn for 2 and 1 with
 its factor of five left in. UnitStep a b says b is a, or at squared distance one from a. A Spot is a time
 and two places in whole numbers; one spot is before another when the second is not earlier and its
 squared distance in place is at most its squared distance in time.
-/
import Mathlib.Order.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.RoundCone

/-- The number of steps along rows and columns from the start to `v` on a square grid. -/
def hopCount (v : ℤ × ℤ) : ℕ := v.1.natAbs + v.2.natAbs

/-- The squared distance of a whole point from the start. -/
def sqLen (v : ℤ × ℤ) : ℤ := v.1 ^ 2 + v.2 ^ 2

/-- The squared distance of a rational point from the start. -/
def sqLenQ (v : ℚ × ℚ) : ℚ := v.1 ^ 2 + v.2 ^ 2

/-- The turn belonging to a pair of whole numbers. -/
def pairTurn (p q : ℤ) (v : ℚ × ℚ) : ℚ × ℚ :=
  ((((p : ℚ) ^ 2 - (q : ℚ) ^ 2) * v.1 - 2 * (p : ℚ) * (q : ℚ) * v.2) / ((p : ℚ) ^ 2 + (q : ℚ) ^ 2),
    (2 * (p : ℚ) * (q : ℚ) * v.1 + ((p : ℚ) ^ 2 - (q : ℚ) ^ 2) * v.2) / ((p : ℚ) ^ 2 + (q : ℚ) ^ 2))

/-- The three-four-five turn with its factor of five left in. -/
def turn345 (v : ℤ × ℤ) : ℤ × ℤ := (3 * v.1 - 4 * v.2, 4 * v.1 + 3 * v.2)

/-- `b` is `a`, or at squared distance one from `a`. -/
def UnitStep (a b : ℚ × ℚ) : Prop := b = a ∨ (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 = 1

/-- A time and two places, in whole numbers. -/
@[ext] structure Spot where
  t : ℤ
  x : ℤ
  y : ℤ

/-- One spot is before another when the second is not earlier and is at least as late as it is far. -/
instance : PartialOrder Spot where
  le a b := 0 ≤ b.t - a.t ∧ (b.x - a.x) ^ 2 + (b.y - a.y) ^ 2 ≤ (b.t - a.t) ^ 2
  le_refl a := by
    constructor <;> simp
  le_trans a b c hab hbc := by
    obtain ⟨h1, h2⟩ := hab
    obtain ⟨h3, h4⟩ := hbc
    have key : ∀ T S X Y P Q : ℤ, 0 ≤ T → 0 ≤ S → X ^ 2 + Y ^ 2 ≤ T ^ 2 → P ^ 2 + Q ^ 2 ≤ S ^ 2 →
        (X + P) ^ 2 + (Y + Q) ^ 2 ≤ (T + S) ^ 2 := by
      intro T S X Y P Q hT hS hXY hPQ
      by_cases h : X * P + Y * Q ≤ T * S
      · nlinarith
      · have hlt : T * S < X * P + Y * Q := lt_of_not_ge h
        have hTS : 0 ≤ T * S := mul_nonneg hT hS
        have a1 : (T * S) ^ 2 < (X * P + Y * Q) ^ 2 := by nlinarith
        have a2 : (X * P + Y * Q) ^ 2 + (X * Q - Y * P) ^ 2 = (X ^ 2 + Y ^ 2) * (P ^ 2 + Q ^ 2) := by
          ring
        have a3 : (X ^ 2 + Y ^ 2) * (P ^ 2 + Q ^ 2) ≤ T ^ 2 * S ^ 2 :=
          mul_le_mul hXY hPQ (add_nonneg (sq_nonneg P) (sq_nonneg Q)) (sq_nonneg T)
        nlinarith [sq_nonneg (X * Q - Y * P)]
    have h := key (b.t - a.t) (c.t - b.t) (b.x - a.x) (b.y - a.y) (c.x - b.x) (c.y - b.y) h1 h3 h2 h4
    have e1 : c.t - a.t = (b.t - a.t) + (c.t - b.t) := by ring
    have e2 : c.x - a.x = (b.x - a.x) + (c.x - b.x) := by ring
    have e3 : c.y - a.y = (b.y - a.y) + (c.y - b.y) := by ring
    refine ⟨by linarith, ?_⟩
    rw [e1, e2, e3]
    exact h
  le_antisymm a b hab hba := by
    obtain ⟨h1, h2⟩ := hab
    obtain ⟨h3, _⟩ := hba
    have ht : b.t - a.t = 0 := by linarith
    rw [ht] at h2
    have hx : (b.x - a.x) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (b.y - a.y)]) (sq_nonneg _)
    have hy : (b.y - a.y) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (b.x - a.x)]) (sq_nonneg _)
    have hx' : b.x - a.x = 0 := by simpa using hx
    have hy' : b.y - a.y = 0 := by simpa using hy
    ext <;> linarith

end APFPaper6.RoundCone
