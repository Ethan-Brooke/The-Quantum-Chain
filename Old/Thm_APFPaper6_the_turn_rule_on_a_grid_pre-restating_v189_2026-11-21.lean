/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_turn_rule_on_a_grid
title: What the eighth-turn rule does on a square grid: three ways on at each record; a top that is two-fold, one pattern with the four headings alike and one with the number turning with the heading; and a spread that grows as the square of the number of records, is round, and has a quarter of the square of the hop rate
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_TurnRule; Thm_APFPaper6_fully_round_forces_the_eighth_turn (the rule's corner is
 forced by the ruling, given this seat's reading). Thm_APFPaper6_second_order_counts_on_a_grid_are_round
 (pass 58: ways counted once each have mean squared distance n: no rate).
 Thm_APFPaper6_ways_that_cancel_spread_at_a_rate (pass 59: the stand-in rule; half the square of the hop
 rate). Paper 5 Supplement v7.33:1616-1646, as quoted in the other seat's tee-up of 2026-11-18 and not
 re-read: the carrier W_A is two-dimensional. Codebank `apf/gauge.py`, 1236, as quoted there: "(R2) A
 faithful pseudoreal 2-dimensional carrier". The rule of Kac and Ward (1952) for the Ising model, as
 returned by a web search on 2026-11-19 (arXiv 1303.3017 and 1709.06052, excerpts only, papers NOT read):
 between two directed edges that follow one another the factor is the exponential of i times half the
 turning angle, and nothing for an edge reversed. The rule here has that shape; theirs keeps every corner
 at one weight, which whole numbers cannot.
consumes_inputs: none. SUPPLIED: the square grid; the reading that a corner is a quarter turn of what is
 held.
statement: (three_ways_on) one, (1, 1) and (1, -1) total (3, 0). (table_all_alike,
 table_number_with_heading) the pattern with (1, 0) at every heading, and the pattern (1, 0), (0, 1),
 (-1, 0), (0, -1) at east, north, west, south, each come back three times over.
 (table_number_against_heading, table_alternating) the patterns (1, 0), (0, -1), (-1, 0), (0, 1) and
 (1, 0), (-1, 0), (1, 0), (-1, 0) each come back reversed. (table_twice) for every pattern, two records are twice
 one record and three times none. (turn_count) the total of the numbers of the ways of t records is 3 to
 the t, with no second part. (turn_spread_formula) thirty-two times the two parts of the total of the
 squared reading p x + q y, from any place and heading, in closed form.
 (turn_spread_over_the_four_headings) from the start, added over the four headings: eight times the
 first part is (p squared and q squared) times (3 to the t times (8 t squared + 4 t + 3), less 3 or plus
 3 as t is even or odd), and the second part is nothing. (the_turn_spread_is_round) so two directions
 with the same square have the same spread.
reading: divided by the total, four times 3 to the t, the spread along a unit direction is t squared over
 4, and t over 8, and a little. It grows as the square of the number of records: a rate. The square of
 the rate is a quarter: half a hop a record. The stand-in rule of pass 59 gave a half of the square;
 ways that turn corners go slower. The top is two-fold with nothing put in to make it so: the two
 patterns are the number not turning with the heading, and turning once with it.
not_claimed: that this is the ledger's rule (it rests on this seat's reading of what a corner is); the
 spread of the weight, which is of the second degree in these numbers (computed by machine only; see the
 note); a wave equation; spin; the speed of light.
-/
import Definitions.Def_APFPaper6_TurnRule
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.TurnRule

theorem three_ways_on :
    ((1 : ℤ) + (1 : ℤ) + (1 : ℤ), (0 : ℤ) + (1 : ℤ) + (-1 : ℤ)) = ((3 : ℤ), (0 : ℤ)) := by
  norm_num

theorem table_all_alike :
    tableStep ((1 : ℤ), (1 : ℤ)) ⟨(1, 0), (1, 0), (1, 0), (1, 0)⟩ = ⟨(3, 0), (3, 0), (3, 0), (3, 0)⟩ := by
  unfold tableStep gmul
  norm_num

/-- The pattern in which the number turns with the heading also comes back three times over. -/
theorem table_number_with_heading :
    tableStep ((1 : ℤ), (1 : ℤ)) ⟨(1, 0), (0, 1), (-1, 0), (0, -1)⟩ =
      ⟨(3, 0), (0, 3), (-3, 0), (0, -3)⟩ := by
  unfold tableStep gmul
  norm_num

theorem table_number_against_heading :
    tableStep ((1 : ℤ), (1 : ℤ)) ⟨(1, 0), (0, -1), (-1, 0), (0, 1)⟩ =
      ⟨(-1, 0), (0, 1), (1, 0), (0, -1)⟩ := by
  unfold tableStep gmul
  norm_num

theorem table_alternating :
    tableStep ((1 : ℤ), (1 : ℤ)) ⟨(1, 0), (-1, 0), (1, 0), (-1, 0)⟩ =
      ⟨(-1, 0), (1, 0), (-1, 0), (1, 0)⟩ := by
  unfold tableStep gmul
  norm_num

/-- Two records are twice one record and three times none. -/
theorem table_twice (x : Headings) :
    tableStep ((1 : ℤ), (1 : ℤ)) (tableStep ((1 : ℤ), (1 : ℤ)) x) =
      ⟨twoPlusThree (tableStep ((1 : ℤ), (1 : ℤ)) x).east x.east,
        twoPlusThree (tableStep ((1 : ℤ), (1 : ℤ)) x).north x.north,
        twoPlusThree (tableStep ((1 : ℤ), (1 : ℤ)) x).west x.west,
        twoPlusThree (tableStep ((1 : ℤ), (1 : ℤ)) x).south x.south⟩ := by
  unfold tableStep twoPlusThree gmul
  ext <;> dsimp only <;> ring

theorem turn_count (t : ℕ) (a h : ℤ × ℤ) : turnTotal t (fun _ => 1) a h = (3 ^ t, 0) := by
  induction t generalizing a h with
  | zero => simp [turnTotal]
  | succ k ih =>
    simp only [turnTotal, ih]
    apply Prod.ext <;> dsimp only <;> ring

/-- The total of the squared reading, from any place and heading, in closed form. -/
theorem turn_spread_formula (t : ℕ) (p q : ℤ) (a h : ℤ × ℤ) :
    32 * (turnTotal t (fun v => (p * v.1 + q * v.2) ^ 2) a h).1 =
        32 * 3 ^ t * (p * a.1 + q * a.2) ^ 2 +
          (3 ^ t * (32 * t - 8) + 8 * (-1) ^ t) * (p * a.1 + q * a.2) * (p * h.1 + q * h.2) +
          (3 ^ t * (8 * t ^ 2 + 3) + (-1) ^ t * (4 * t - 3)) * (p * h.1 + q * h.2) ^ 2 +
          (3 ^ t * (8 * t ^ 2 + 8 * t + 3) - (-1) ^ t * (4 * t + 3)) * (-p * h.2 + q * h.1) ^ 2 ∧
      32 * (turnTotal t (fun v => (p * v.1 + q * v.2) ^ 2) a h).2 =
        (3 ^ t * (32 * t + 8) - 8 * (-1) ^ t) * (p * a.1 + q * a.2) * (-p * h.2 + q * h.1) +
          (3 ^ t * (-8 * t + 4) - (-1) ^ t * (8 * t + 4)) * (p * h.1 + q * h.2) *
            (-p * h.2 + q * h.1) := by
  induction t generalizing a h with
  | zero =>
    simp only [turnTotal]
    constructor
    · push_cast
      ring
    · push_cast
      ring
  | succ k ih =>
    obtain ⟨s1, s2⟩ := ih (a.1 + h.1, a.2 + h.2) h
    obtain ⟨l1, l2⟩ := ih (a.1 - h.2, a.2 + h.1) (-h.2, h.1)
    obtain ⟨r1, r2⟩ := ih (a.1 + h.2, a.2 - h.1) (h.2, -h.1)
    dsimp only at s1 s2 l1 l2 r1 r2
    simp only [turnTotal]
    constructor
    · push_cast
      linear_combination s1 + l1 - l2 + r1 + r2
    · push_cast
      linear_combination s2 + l1 + l2 + r2 - r1

/-- From the start, over the four headings: the spread of the turn rule. -/
theorem turn_spread_over_the_four_headings (t : ℕ) (p q : ℤ) :
    8 * ((turnTotal t (fun v => (p * v.1 + q * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) ((1 : ℤ), (0 : ℤ))).1 +
        (turnTotal t (fun v => (p * v.1 + q * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) ((0 : ℤ), (1 : ℤ))).1 +
        (turnTotal t (fun v => (p * v.1 + q * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) ((-1 : ℤ), (0 : ℤ))).1 +
        (turnTotal t (fun v => (p * v.1 + q * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) ((0 : ℤ), (-1 : ℤ))).1) =
        (p ^ 2 + q ^ 2) * (3 ^ t * (8 * t ^ 2 + 4 * t + 3) - 3 * (-1) ^ t) ∧
      (turnTotal t (fun v => (p * v.1 + q * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) ((1 : ℤ), (0 : ℤ))).2 +
        (turnTotal t (fun v => (p * v.1 + q * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) ((0 : ℤ), (1 : ℤ))).2 +
        (turnTotal t (fun v => (p * v.1 + q * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) ((-1 : ℤ), (0 : ℤ))).2 +
        (turnTotal t (fun v => (p * v.1 + q * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) ((0 : ℤ), (-1 : ℤ))).2 = 0 := by
  obtain ⟨e1, e2⟩ := turn_spread_formula t p q ((0 : ℤ), (0 : ℤ)) ((1 : ℤ), (0 : ℤ))
  obtain ⟨n1, n2⟩ := turn_spread_formula t p q ((0 : ℤ), (0 : ℤ)) ((0 : ℤ), (1 : ℤ))
  obtain ⟨w1, w2⟩ := turn_spread_formula t p q ((0 : ℤ), (0 : ℤ)) ((-1 : ℤ), (0 : ℤ))
  obtain ⟨s1, s2⟩ := turn_spread_formula t p q ((0 : ℤ), (0 : ℤ)) ((0 : ℤ), (-1 : ℤ))
  dsimp only at e1 e2 n1 n2 w1 w2 s1 s2
  constructor
  · have key : 4 * (8 * ((turnTotal t (fun v => (p * v.1 + q * v.2) ^ 2) ((0 : ℤ), (0 : ℤ))
        ((1 : ℤ), (0 : ℤ))).1 +
        (turnTotal t (fun v => (p * v.1 + q * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) ((0 : ℤ), (1 : ℤ))).1 +
        (turnTotal t (fun v => (p * v.1 + q * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) ((-1 : ℤ), (0 : ℤ))).1 +
        (turnTotal t (fun v => (p * v.1 + q * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) ((0 : ℤ), (-1 : ℤ))).1)) =
        4 * ((p ^ 2 + q ^ 2) * (3 ^ t * (8 * t ^ 2 + 4 * t + 3) - 3 * (-1) ^ t)) := by
      linear_combination e1 + n1 + w1 + s1
    linarith
  · have key : 32 * ((turnTotal t (fun v => (p * v.1 + q * v.2) ^ 2) ((0 : ℤ), (0 : ℤ))
        ((1 : ℤ), (0 : ℤ))).2 +
        (turnTotal t (fun v => (p * v.1 + q * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) ((0 : ℤ), (1 : ℤ))).2 +
        (turnTotal t (fun v => (p * v.1 + q * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) ((-1 : ℤ), (0 : ℤ))).2 +
        (turnTotal t (fun v => (p * v.1 + q * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) ((0 : ℤ), (-1 : ℤ))).2) =
        0 := by
      linear_combination e2 + n2 + w2 + s2
    linarith

theorem the_turn_spread_is_round (t : ℕ) (p q r s : ℤ) (h : p ^ 2 + q ^ 2 = r ^ 2 + s ^ 2) :
    (turnTotal t (fun v => (p * v.1 + q * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) ((1 : ℤ), (0 : ℤ))).1 +
        (turnTotal t (fun v => (p * v.1 + q * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) ((0 : ℤ), (1 : ℤ))).1 +
        (turnTotal t (fun v => (p * v.1 + q * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) ((-1 : ℤ), (0 : ℤ))).1 +
        (turnTotal t (fun v => (p * v.1 + q * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) ((0 : ℤ), (-1 : ℤ))).1 =
      (turnTotal t (fun v => (r * v.1 + s * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) ((1 : ℤ), (0 : ℤ))).1 +
        (turnTotal t (fun v => (r * v.1 + s * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) ((0 : ℤ), (1 : ℤ))).1 +
        (turnTotal t (fun v => (r * v.1 + s * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) ((-1 : ℤ), (0 : ℤ))).1 +
        (turnTotal t (fun v => (r * v.1 + s * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) ((0 : ℤ), (-1 : ℤ))).1 := by
  have h1 := (turn_spread_over_the_four_headings t p q).1
  have h2 := (turn_spread_over_the_four_headings t r s).1
  rw [h] at h1
  linarith

end APFPaper6.TurnRule
