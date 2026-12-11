/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_fully_round_forces_the_eighth_turn
title: If every left corner multiplies a way's number by one whole-number pair and every right corner by its mirror, then "once fully round is the reverse" holds exactly when the two parts of that pair have equal squares; that is exactly when the two ways of turning straight back cancel each other; and the smallest such pair is (1, 1), which doubles the weight
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_TurnRule. The author's ruling of 2026-11-19 05:17 HST (see the definition file). It
 enters here as the HYPOTHESIS of the first theorem, in this seat's typing: four left corners multiply a
 way's number by a whole number less than nothing. The other seat's pass 137 (`eighth_of_one_way`,
 `weight4_eighth`: an eighth on doubles the weight; `no_eighth_turn_at_equal_weight`) and pass 139
 (`four_holds_are_the_reverse`), read as memos; not imported and not compared in Lean.
consumes_inputs: none.
statement: (four_corners) the fourth power of (a, b), spelled out. (fully_round_is_the_reverse_iff) four
 left corners multiply by a whole number less than nothing exactly when a squared is b squared and a is
 not nothing; the number is then minus four times the fourth power of a.
 (turning_back_cancels_iff) two left corners and two right corners total nothing exactly when a squared is
 b squared. (fully_round_reverses_iff_turning_back_cancels) so, for a not nothing, the two conditions are
 one. (a_left_then_a_right_is_no_turn) a left corner then a right one multiplies by the weight of the
 pair. (the_smallest_such_pair, one_one_is_such_a_pair) the weight of such a pair is at least two, and
 (1, 1) has weight two. (a_corner_doubles_the_weight) under (1, 1) a corner doubles the weight of a way's
 number. (the_other_sign_differs_by_the_corners) the pair (-1, -1) gives the same as (1, 1) but for one
 reversal at each corner.
reading: the ruling says what once fully round does. With corners acting alike it leaves no choice of the
 turn at a corner but an eighth, and in whole numbers no smaller one than (1, 1). Turning straight back
 can be done by the left or by the right; the two differ by once fully round, so by the ruling they are
 reverses, and here they total nothing. So a way does not turn straight back: not as a further rule, but
 as a consequence.
not_claimed: that a corner of a way on a grid is a quarter turn of what it holds (this seat's reading);
 that corners act alike; that ways carry numbers; that the ruling is derived.
-/
import Definitions.Def_APFPaper6_TurnRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option autoImplicit false
namespace APFPaper6.TurnRule

theorem four_corners (a b : ℤ) :
    gmul (gmul (a, b) (a, b)) (gmul (a, b) (a, b)) =
      ((a ^ 2 - b ^ 2) ^ 2 - 4 * a ^ 2 * b ^ 2, 4 * a * b * (a ^ 2 - b ^ 2)) := by
  unfold gmul
  apply Prod.ext <;> dsimp only <;> ring

/-- Once fully round is the reverse exactly when the corner is an eighth turn. -/
theorem fully_round_is_the_reverse_iff (a b : ℤ) :
    (∃ m : ℤ, 0 < m ∧ gmul (gmul (a, b) (a, b)) (gmul (a, b) (a, b)) = (-m, 0)) ↔
      (a ^ 2 = b ^ 2 ∧ a ≠ 0) := by
  rw [four_corners]
  constructor
  · rintro ⟨m, hm, h⟩
    have h1 : (a ^ 2 - b ^ 2) ^ 2 - 4 * a ^ 2 * b ^ 2 = -m := (Prod.ext_iff.mp h).1
    have h2 : 4 * a * b * (a ^ 2 - b ^ 2) = 0 := (Prod.ext_iff.mp h).2
    have hsq : a ^ 2 = b ^ 2 := by
      by_contra hne
      have hd : a ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr hne
      have hab : 4 * a * b = 0 := by
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact h3
        · exact absurd h3 hd
      have hab2 : 4 * a ^ 2 * b ^ 2 = 0 := by
        have : 4 * (4 * a ^ 2 * b ^ 2) = (4 * a * b) ^ 2 := by ring
        rw [hab] at this
        linarith
      nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
    refine ⟨hsq, ?_⟩
    intro ha
    rw [ha] at hsq h1
    have hb : b ^ 2 = 0 := by linarith
    rw [hb] at h1
    norm_num at h1
    linarith
  · rintro ⟨hsq, ha⟩
    refine ⟨4 * a ^ 4, ?_, ?_⟩
    · have : 0 < a ^ 2 := by positivity
      nlinarith
    · apply Prod.ext
      · dsimp only
        rw [← hsq]
        ring
      · dsimp only
        rw [← hsq]
        ring

/-- The two ways of turning straight back cancel exactly when the corner is an eighth turn. -/
theorem turning_back_cancels_iff (a b : ℤ) :
    ((gmul (a, b) (a, b)).1 + (gmul (a, -b) (a, -b)).1 = 0 ∧
      (gmul (a, b) (a, b)).2 + (gmul (a, -b) (a, -b)).2 = 0) ↔ a ^ 2 = b ^ 2 := by
  unfold gmul
  dsimp only
  constructor
  · rintro ⟨h1, _⟩
    nlinarith
  · intro h
    constructor
    · nlinarith
    · ring

theorem fully_round_reverses_iff_turning_back_cancels (a b : ℤ) (ha : a ≠ 0) :
    (∃ m : ℤ, 0 < m ∧ gmul (gmul (a, b) (a, b)) (gmul (a, b) (a, b)) = (-m, 0)) ↔
      ((gmul (a, b) (a, b)).1 + (gmul (a, -b) (a, -b)).1 = 0 ∧
        (gmul (a, b) (a, b)).2 + (gmul (a, -b) (a, -b)).2 = 0) := by
  rw [fully_round_is_the_reverse_iff, turning_back_cancels_iff]
  constructor
  · rintro ⟨h, _⟩
    exact h
  · intro h
    exact ⟨h, ha⟩

theorem a_left_then_a_right_is_no_turn (a b : ℤ) :
    gmul (a, b) (a, -b) = (a ^ 2 + b ^ 2, 0) := by
  unfold gmul
  apply Prod.ext <;> dsimp only <;> ring

theorem the_smallest_such_pair (a b : ℤ) (hsq : a ^ 2 = b ^ 2) (ha : a ≠ 0) :
    2 ≤ a ^ 2 + b ^ 2 := by
  have h1 : 0 < a ^ 2 := by positivity
  have h2 : (1 : ℤ) ≤ a ^ 2 := h1
  linarith

theorem one_one_is_such_a_pair :
    gmul (gmul ((1 : ℤ), (1 : ℤ)) (1, 1)) (gmul ((1 : ℤ), (1 : ℤ)) (1, 1)) = ((-4 : ℤ), (0 : ℤ)) := by
  unfold gmul
  apply Prod.ext <;> norm_num

/-- Under the eighth turn (1, 1) a corner doubles the weight of a way's number. -/
theorem a_corner_doubles_the_weight (z : ℤ × ℤ) :
    (gmul ((1 : ℤ), (1 : ℤ)) z).1 ^ 2 + (gmul ((1 : ℤ), (1 : ℤ)) z).2 ^ 2 =
      2 * (z.1 ^ 2 + z.2 ^ 2) := by
  unfold gmul
  dsimp only
  ring

theorem the_other_sign_differs_by_the_corners (z : ℤ × ℤ) :
    gmul ((-1 : ℤ), (-1 : ℤ)) z =
      (-(gmul ((1 : ℤ), (1 : ℤ)) z).1, -(gmul ((1 : ℤ), (1 : ℤ)) z).2) := by
  unfold gmul
  apply Prod.ext <;> dsimp only <;> ring

end APFPaper6.TurnRule
