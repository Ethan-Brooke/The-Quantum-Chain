/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_keeping_the_weight_forces_the_right_corner_and_once_fully_round_is_the_reverse
title: With two directions, straight on as one, one pair on every left corner and one on every right, the rule keeps the weight exactly when the right corner is minus the mirror of the left and the two parts of the left corner have equal squares; so keeping the weight gives the signs of the corners and, where there are corners, makes once fully round the reverse
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_CornersOfAnySize (pass 111); Def_APFPaper6_TheKeptRule (pass 67);
 Thm_APFPaper6_fully_round_forces_the_eighth_turn (pass 60). The author's rulings of 2026-11-19: 05:17 HST
 (once fully round is the reverse; the pull-back seat's record), 07:30 HST (a corner is a quarter turn
 of what it holds), 11:32 HST (RULING_the_signs_of_the_corners_are_set_by_going_back_2026-11-19). Paper 5
 Supplement v7.33, 1661-1672 (reversible ledger isometry) and 1686-1705 (effective local Held-circle
 holonomy), read for this file. The author, 2026-11-20 13:10 HST: "Both of your sentences are approved,
 let’s try to derive them and type the lead next".
consumes_inputs: none. SUPPLIED DATA: the grid with two directions, one hop a record, a way's number a
 whole-number pair that multiplies along the way and adds where ways meet, straight on as one, the same
 pair on every left corner and the same on every right, no move straight back in one record.
statement: (the_table_times_its_mirror_for_corners_of_any_size) with (a, b) on the left corners and
 (c, d) on the right, the table times its mirror is (1 + a^2 + b^2 + c^2 + d^2, 0) at one heading,
 (a + c, d - b) from a heading to the one on its left, (a + c, b - d) to the one on its right, and
 (2 (a c + b d), 0) to the opposite one. (keeping_the_weight_iff) it is one whole number on the diagonal
 and nothing off it exactly when c = -a, d = b and a^2 = b^2.
 (keeping_the_weight_makes_the_right_corner_minus_the_mirror_of_the_left) so the right corner is minus
 the mirror of the left. (keeping_the_weight_makes_once_fully_round_the_reverse) and, if a is not
 nought, four left corners multiply by minus a positive whole number, and so do four right corners.
 (keeping_the_weight_makes_a_left_then_a_right_the_reverse_and_turning_back_cancel) a left then a right
 multiplies by (-(a^2 + b^2), 0), and two lefts and two rights total nothing.
 (the_kept_corners_are_of_this_kind, the_kept_table_times_its_mirror_is_of_this_kind,
 the_kept_rule_keeps_the_weight_by_this_test) with (1, 1) and (-1, 1) these are the kept rule's own
 corners and table, and the test gives five on the diagonal.
 CONTROLS. (once_fully_round_the_reverse_does_not_keep_the_weight) with the right corner the plain
 mirror of the left, once fully round is the reverse and the weight is not kept.
 (keeping_the_weight_does_not_fix_the_size_of_a_corner) (2, 2) with (-2, 2) keeps it at seventeen.
 (going_straight_on_only_keeps_the_weight) no corners keeps it at one.
 (keeping_the_weight_does_not_pick_a_hand) (1, -1) with (-1, -1) keeps it at five.
reading: in this arithmetic the author's ruling that once fully round is the reverse is not needed
 beside the rule's keeping the weight: where a rule has corners and keeps the weight, once fully round
 is the reverse. The other way round fails. Paper 5's Supplement gets the same from the same place: a
 loop closed with its reversal is the identity, so the ledger form is kept (1661-1672), and from that
 with its other premises the quarter turn taken twice is the reversal (1686-1705).
not_claimed: that the weight is kept. That is the form in which the author's ruling of 2026-11-19
 11:32 HST is used (one record of the rule keeps no record, so the rule read backwards undoes the rule);
 it is NOT typed from "a process that keeps no record erases nothing held" here or anywhere. That a
 way carries a number that multiplies along the way and adds where ways meet (approved by the author
 on 2026-11-20 13:10 HST as a sentence; not derived). That every left corner carries the same pair, or
 that straight on is one: both supplied. The size of a corner: not fixed by this test. Which hand: not
 fixed. Anything with three directions; there pass 67 has the multiple of the filed corner forced and
 nothing of this kind for a corner of any shape. Anything about what is counted, a chance, or Born.
-/
import Definitions.Def_APFPaper6_CornersOfAnySize
import Theorems.Thm_APFPaper6_fully_round_forces_the_eighth_turn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.TurnRule

theorem the_table_times_its_mirror_for_corners_of_any_size (a b c d : ℤ) (h g : Dir4) :
    gramLR (a, b) (c, d) h g =
      if h = g then (1 + a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2, 0)
      else if g = moveDir Move.left h then (a + c, d - b)
      else if g = moveDir Move.right h then (a + c, b - d)
      else (2 * (a * c + b * d), 0) := by
  cases h <;> cases g <;>
    simp [gramLR, sum4, cornerLR, moveDir, gmul, gconj] <;>
    first
      | (constructor <;> ring)
      | ring

/-- Keeping the weight: the table times its mirror is one whole number on the diagonal and nothing off
it. That holds exactly when the right corner is minus the mirror of the left and the two parts of the
left corner have equal squares. -/
theorem keeping_the_weight_iff (a b c d : ℤ) :
    (∃ w : ℤ, ∀ h g : Dir4, gramLR (a, b) (c, d) h g = if h = g then (w, 0) else (0, 0)) ↔
      (c = -a ∧ d = b ∧ a ^ 2 = b ^ 2) := by
  constructor
  · rintro ⟨w, hk⟩
    have e1 := hk Dir4.east Dir4.north
    have e2 := hk Dir4.east Dir4.west
    rw [the_table_times_its_mirror_for_corners_of_any_size] at e1 e2
    simp [moveDir] at e1 e2
    obtain ⟨e1a, e1b⟩ := e1
    have hc : c = -a := by linarith
    have hd : d = b := by linarith
    refine ⟨hc, hd, ?_⟩
    rw [hc, hd] at e2
    nlinarith [e2]
  · rintro ⟨hc, hd, hsq⟩
    refine ⟨1 + 4 * a ^ 2, ?_⟩
    intro h g
    rw [the_table_times_its_mirror_for_corners_of_any_size, hc, hd]
    cases h <;> cases g <;> simp [moveDir] <;> nlinarith [hsq]

/-- So keeping the weight makes the right corner minus the mirror of the left. -/
theorem keeping_the_weight_makes_the_right_corner_minus_the_mirror_of_the_left (a b c d : ℤ)
    (hk : ∃ w : ℤ, ∀ h g : Dir4, gramLR (a, b) (c, d) h g = if h = g then (w, 0) else (0, 0)) :
    (c, d) = (-(gconj (a, b)).1, -(gconj (a, b)).2) := by
  obtain ⟨hc, hd, _⟩ := (keeping_the_weight_iff a b c d).1 hk
  simp [gconj, hc, hd]

/-- And where there are corners at all, keeping the weight makes once fully round the reverse: four
left corners multiply by minus a positive whole number, and so do four right corners. -/
theorem keeping_the_weight_makes_once_fully_round_the_reverse (a b c d : ℤ) (ha : a ≠ 0)
    (hk : ∃ w : ℤ, ∀ h g : Dir4, gramLR (a, b) (c, d) h g = if h = g then (w, 0) else (0, 0)) :
    (∃ m : ℤ, 0 < m ∧ gmul (gmul (a, b) (a, b)) (gmul (a, b) (a, b)) = (-m, 0)) ∧
      (∃ m : ℤ, 0 < m ∧ gmul (gmul (c, d) (c, d)) (gmul (c, d) (c, d)) = (-m, 0)) := by
  obtain ⟨hc, hd, hsq⟩ := (keeping_the_weight_iff a b c d).1 hk
  refine ⟨(fully_round_is_the_reverse_iff a b).2 ⟨hsq, ha⟩, ?_⟩
  refine (fully_round_is_the_reverse_iff c d).2 ⟨?_, ?_⟩
  · rw [hc, hd]; nlinarith [hsq]
  · rw [hc]; exact neg_ne_zero.mpr ha

/-- Under a rule that keeps the weight, a left corner then a right one is the reverse, and the two
ways of turning straight back, two lefts and two rights, total nothing. -/
theorem keeping_the_weight_makes_a_left_then_a_right_the_reverse_and_turning_back_cancel
    (a b c d : ℤ)
    (hk : ∃ w : ℤ, ∀ h g : Dir4, gramLR (a, b) (c, d) h g = if h = g then (w, 0) else (0, 0)) :
    gmul (a, b) (c, d) = (-(a ^ 2 + b ^ 2), 0) ∧
      (gmul (a, b) (a, b)).1 + (gmul (c, d) (c, d)).1 = 0 ∧
      (gmul (a, b) (a, b)).2 + (gmul (c, d) (c, d)).2 = 0 := by
  obtain ⟨hc, hd, hsq⟩ := (keeping_the_weight_iff a b c d).1 hk
  rw [hc, hd]
  unfold gmul
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply Prod.ext <;> dsimp only <;> ring
  · nlinarith [hsq]
  · ring

/-- The corners of the kept rule are corners of this kind, with (1, 1) on the left and (-1, 1) on the
right. -/
theorem the_kept_corners_are_of_this_kind (h d : Dir4) :
    cornerLR (1, 1) (-1, 1) h d = cornerS (fun _ => false) (fun _ => true) h d := by
  cases h <;> cases d <;> decide

theorem the_kept_table_times_its_mirror_is_of_this_kind (h g : Dir4) :
    gramLR (1, 1) (-1, 1) h g = gramS (fun _ => false) (fun _ => true) h g := by
  cases h <;> cases g <;> decide

/-- The kept rule keeps the weight, at five a record. -/
theorem the_kept_rule_keeps_the_weight_by_this_test :
    ∀ h g : Dir4, gramLR (1, 1) (-1, 1) h g = if h = g then (5, 0) else (0, 0) := by
  intro h g
  cases h <;> cases g <;> decide

/-- The other way round fails. With the right corner the plain mirror of the left, as the rule was
first filed, once fully round is the reverse and the weight is not kept. -/
theorem once_fully_round_the_reverse_does_not_keep_the_weight :
    (∃ m : ℤ, 0 < m ∧ gmul (gmul (1, 1) (1, 1)) (gmul (1, 1) (1, 1)) = (-m, 0)) ∧
      ¬ ∃ w : ℤ, ∀ h g : Dir4, gramLR (1, 1) (1, -1) h g = if h = g then (w, 0) else (0, 0) := by
  refine ⟨(fully_round_is_the_reverse_iff 1 1).2 ⟨by norm_num, by norm_num⟩, ?_⟩
  intro hk
  have h := ((keeping_the_weight_iff 1 1 1 (-1)).1 hk).1
  norm_num at h

/-- Keeping the weight does not fix the size of a corner: the corner (2, 2) with (-2, 2) keeps it
too, at seventeen a record. -/
theorem keeping_the_weight_does_not_fix_the_size_of_a_corner :
    ∀ h g : Dir4, gramLR (2, 2) (-2, 2) h g = if h = g then (17, 0) else (0, 0) := by
  intro h g
  cases h <;> cases g <;> decide

/-- Nor does it ask for corners at all: a rule that only goes straight on keeps the weight. -/
theorem going_straight_on_only_keeps_the_weight :
    ∀ h g : Dir4, gramLR (0, 0) (0, 0) h g = if h = g then (1, 0) else (0, 0) := by
  intro h g
  cases h <;> cases g <;> decide

/-- Nor does it pick a hand: the left corner (1, -1) with the right corner (-1, -1) keeps it. -/
theorem keeping_the_weight_does_not_pick_a_hand :
    ∀ h g : Dir4, gramLR (1, -1) (-1, -1) h g = if h = g then (5, 0) else (0, 0) := by
  intro h g
  cases h <;> cases g <;> decide

end APFPaper6.TurnRule
