/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_what_the_ways_on_a_marks_two_lines_count_together_is_the_knock_apart_count_times_the_ways_on_each_line_so_sides_apart_says_the_two_lines_counts_add_up_and_the_count_is_the_weight
title: Piece 2 of the condition, said from the record side. On one heading, for a table on pairs of unit ways
 that is the same in either order and that the common knock keeps: what the ways on a mark's two lines count
 together, beyond each line alone, is twice the knock-apart count times the ways on the one line times the
 ways on the other. So "sides apart" holds exactly when the two lines' counts add up to the whole. And with
 self-cancel as well, the count on a heading is the self count times the weight of the two differences
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-04 16:49 Pacific: "proceed", to this seat's next step of 16:30: to try
 piece 2 from the record side of the six. A direction, NOT a ruling. This seat's file of 16:30 on the condition
 in two pieces. The builder's control of pass 368 and his row 351 (pass 359) on the poles as ruled. This
 seat's definitions of 1 December, imported. No file of the builder's is imported.
status: PROVED, of any whole-number table on pairs of unit ways with the hypotheses named. NOT shown and not
 claimed: that a count where ways meet is such a table; that the two lines' counts add up; that either
 follows from the six inputs. No form of an input is typed or proposed.
statement: in words. Fix a unit way. Let a and c be how many times a tally holds it and its reverse (one
 line), and b and d how many times it holds its knock and its knock back (the other line).
 1. (what_the_ways_on_the_two_lines_count_together_beyond_each_line_alone_is_twice_the_knock_apart_count_times_the_ways_on_each_line)
    The pair terms between the two lines add to twice the knock-apart count, times a + c, times b + d. They
    read only how many ways each line holds, and not which of them are reverses.
 2. (sides_apart_holds_exactly_when_the_two_lines_counts_add_up_to_the_whole) Two ways a knock apart count
    nothing as a pair, for every way, exactly when those pair terms are nought for every tally: the count of
    the whole is the count on the one line and the count on the other.
 3. (with_self_cancel_and_sides_apart_the_count_on_a_heading_is_the_self_count_times_the_weight_of_the_two_differences)
    With self-cancel and sides apart, the whole count of such a tally is the way's self count times
    (a - c) squared plus (b - d) squared: a multiple of the weight of the two differences.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ATallyOfUnitWaysAtAPlaceEachTheModulatorsTwoOutputsOnAHeadingItsNumberTheOverlapOfTwoWaysAndTheScoreOfTwoTalliesSummedOverPairs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace APFSib.SidesApartAndTheWhole

open APFSib.UnitWays

/-- Statement 1. -/
theorem what_the_ways_on_the_two_lines_count_together_beyond_each_line_alone_is_twice_the_knock_apart_count_times_the_ways_on_each_line
    (P : UWay → UWay → ℤ) (hk : ∀ w w', P (knockU w) (knockU w') = P w w')
    (hsym : ∀ w w', P w w' = P w' w) (w : UWay) (a b c d : ℤ) :
    a * b * (P w (knockU w) + P (knockU w) w)
        + a * d * (P w (knockU (oppU w)) + P (knockU (oppU w)) w)
        + c * b * (P (oppU w) (knockU w) + P (knockU w) (oppU w))
        + c * d * (P (oppU w) (knockU (oppU w)) + P (knockU (oppU w)) (oppU w))
      = 2 * P (knockU w) w * ((a + c) * (b + d)) := by
  have k2 : ∀ x : UWay, knockU (knockU x) = oppU x := by decide
  have k4 : ∀ x : UWay, knockU (knockU (oppU x)) = x := by decide
  have e1 : P w (knockU w) = P (knockU w) w := hsym _ _
  have e2 : P w (knockU (oppU w)) = P (knockU w) w := by
    have h := hk w (knockU (oppU w))
    rw [k4 w] at h
    exact h.symm
  have e2' : P (knockU (oppU w)) w = P (knockU w) w := by rw [hsym, e2]
  have e3 : P (oppU w) (knockU w) = P (knockU w) w := by
    rw [← k2 w]; exact hk (knockU w) w
  have e3' : P (knockU w) (oppU w) = P (knockU w) w := by rw [hsym, e3]
  have e4' : P (knockU (oppU w)) (oppU w) = P (knockU w) w := by
    rw [← k2 w, hk, hk]
  have e4 : P (oppU w) (knockU (oppU w)) = P (knockU w) w := by rw [hsym, e4']
  rw [e1, e2, e2', e3, e3', e4, e4']
  ring

/-- Statement 2. -/
theorem sides_apart_holds_exactly_when_the_two_lines_counts_add_up_to_the_whole
    (P : UWay → UWay → ℤ) (hk : ∀ w w', P (knockU w) (knockU w') = P w w')
    (hsym : ∀ w w', P w w' = P w' w) :
    (∀ w, P (knockU w) w = 0) ↔
      ∀ (w : UWay) (a b c d : ℤ),
        a * b * (P w (knockU w) + P (knockU w) w)
          + a * d * (P w (knockU (oppU w)) + P (knockU (oppU w)) w)
          + c * b * (P (oppU w) (knockU w) + P (knockU w) (oppU w))
          + c * d * (P (oppU w) (knockU (oppU w)) + P (knockU (oppU w)) (oppU w)) = 0 := by
  constructor
  · intro hq w a b c d
    rw [what_the_ways_on_the_two_lines_count_together_beyond_each_line_alone_is_twice_the_knock_apart_count_times_the_ways_on_each_line
      P hk hsym w a b c d, hq w]
    ring
  · intro h w
    have e := h w 1 1 0 0
    rw [what_the_ways_on_the_two_lines_count_together_beyond_each_line_alone_is_twice_the_knock_apart_count_times_the_ways_on_each_line
      P hk hsym w 1 1 0 0] at e
    linarith

/-- Statement 3. -/
theorem with_self_cancel_and_sides_apart_the_count_on_a_heading_is_the_self_count_times_the_weight_of_the_two_differences
    (P : UWay → UWay → ℤ) (hk : ∀ w w', P (knockU w) (knockU w') = P w w')
    (hsym : ∀ w w', P w w' = P w' w)
    (hs : ∀ w, P (oppU w) w = -P w w) (hq : ∀ w, P (knockU w) w = 0) (w : UWay) (a b c d : ℤ) :
    a * a * P w w + b * b * P (knockU w) (knockU w) + c * c * P (oppU w) (oppU w)
        + d * d * P (knockU (oppU w)) (knockU (oppU w))
        + a * c * (P w (oppU w) + P (oppU w) w)
        + b * d * (P (knockU w) (knockU (oppU w)) + P (knockU (oppU w)) (knockU w))
        + (a * b * (P w (knockU w) + P (knockU w) w)
          + a * d * (P w (knockU (oppU w)) + P (knockU (oppU w)) w)
          + c * b * (P (oppU w) (knockU w) + P (knockU w) (oppU w))
          + c * d * (P (oppU w) (knockU (oppU w)) + P (knockU (oppU w)) (oppU w)))
      = P w w * ((a - c) * (a - c) + (b - d) * (b - d)) := by
  have k2 : ∀ x : UWay, knockU (knockU x) = oppU x := by decide
  have hx := what_the_ways_on_the_two_lines_count_together_beyond_each_line_alone_is_twice_the_knock_apart_count_times_the_ways_on_each_line
    P hk hsym w a b c d
  have d1 : P (knockU w) (knockU w) = P w w := hk w w
  have d2 : P (oppU w) (oppU w) = P w w := by rw [← k2 w, hk, hk]
  have d3 : P (knockU (oppU w)) (knockU (oppU w)) = P w w := by rw [hk, d2]
  have s2 : P (oppU w) w = -P w w := hs w
  have s1 : P w (oppU w) = -P w w := by rw [hsym, s2]
  have s3 : P (knockU w) (knockU (oppU w)) = -P w w := by rw [hk, s1]
  have s4 : P (knockU (oppU w)) (knockU w) = -P w w := by rw [hk, s2]
  linear_combination (b * b) * d1 + (c * c) * d2 + (d * d) * d3 + (a * c) * s1 + (a * c) * s2
    + (b * d) * s3 + (b * d) * s4 + hx + (2 * ((a + c) * (b + d))) * hq w

end APFSib.SidesApartAndTheWhole
