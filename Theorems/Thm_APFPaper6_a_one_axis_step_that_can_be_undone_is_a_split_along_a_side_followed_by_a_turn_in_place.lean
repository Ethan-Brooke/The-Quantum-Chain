/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_a_one_axis_step_that_can_be_undone_is_a_split_along_a_side_followed_by_a_turn_in_place
title: A step of two pieces along one axis that meets the published condition for being undone is a split into two parts that kill each other, followed by a turn in place; the split is a plain number plus and minus a piece that is its own reverse, which is a side or no split; if the step only multiplies at rest the two pieces are fixed by the split; the other way round; such a step is undone by the step of the reversed pieces; and a record of the rule on file is one, with its axis's unit for the side
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-21 11:17 HST, "yes - lets keep pushing here and get as far as we can in
 one go...", to this seat's question on one axis (a direction; no ruling).
 Def_APFPaper6_APieceAsAMemberOfARingAndAStepAlongOneAxis (this pass); the theorem file of pass 161. The
 published work read in passes 154 and 155 (arXiv 1306.1934v2): its eq. 17, and its appendix A, whose
 first steps (A1 to A3) this file goes with for one line.
consumes_inputs: none.
standing: PROVED, with parts in any commutative ring; two theorems ask more of the ring and say so.
 Nothing here is derived from the declared inputs. "Can be undone" is the published condition, typed;
 that the author's ruling of 2026-11-20 16:48 HST gives it is NOT shown.
statement: P and M are the two pieces of a step along one axis; n is the plain number in the condition.
 (a_one_axis_step_that_can_be_undone_is_a_split_followed_by_a_turn_in_place) THE THEOREM. The two pieces
 together, P + M, times their reverse are n, either way round: a turn in place. The reverse of P times P,
 and the reverse of M times M, kill each other either way round, and each times itself is n times
 itself: the two parts of a split. And n times P is the turn after the first part, n times M the turn
 after the second.
 (the_two_parts_of_the_split_are_a_plain_number_plus_and_minus_a_piece_that_is_its_own_reverse) the
 difference of the two parts is its own reverse and times itself is n times n; twice the first part is
 n plus it, twice the second n minus it.
 (a_piece_that_is_its_own_reverse_has_a_plain_near_side_and_no_first_part_on_the_far_side) where what
 gives nothing when doubled is nothing.
 (the_square_of_a_piece_that_is_its_own_reverse).
 (the_split_is_along_a_side_or_is_no_split) where also the ring has no divisors of nothing: such a
 piece whose square is n times n has nothing on the near side and a far side of three parts whose
 squares add to n times n (A SIDE), or nothing on the far side and a plain number on the near side
 whose square is n times n (NO SPLIT: one piece is everything).
 (a_one_axis_step_that_can_be_undone_and_only_multiplies_at_rest_is_fixed_by_its_split) if P + M is a
 plain number m: m times P is the first part, m times M the second, 2m times P is n plus the
 difference, 2m times M is n minus it, and m times m is n.
 (a_turn_in_place_after_a_split_along_a_side_can_be_undone) THE OTHER WAY ROUND: for V with V times
 its reverse m either way round, and D its own reverse with square k times k, the pieces V (k + D)
 and V (k - D) meet the condition with n = 4 k k m.
 (a_one_axis_step_that_meets_the_condition_is_undone_by_the_step_of_the_reversed_pieces) running the
 step and then the step of the reversed pieces gives every number back, times n.
 (a_record_of_the_rule_is_a_step_along_one_axis),
 (a_record_of_the_rule_on_file_can_be_undone_only_doubles_at_rest_and_splits_along_its_axis) for the
 three axes: the condition holds with n = 4, P + M is the plain number 2, and the difference of the
 two parts is minus four times the axis's unit on the far side.
 The other theorems are steps on the way.
not_claimed: that a record goes along one axis (put in); that a record only multiplies at rest (a
 CONDITION here; the author's ruling that a turn in place is a hold is NOT typed as giving it); which
 side a record splits along; that the no-split case is ruled out; anything from the inputs.
-/
import Definitions.Def_APFPaper6_APieceAsAMemberOfARingAndAStepAlongOneAxis
import Theorems.Thm_APFPaper6_our_step_on_the_eight_corners_meets_the_published_conditions_and_is_three_records_of_the_rule
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TypeStar

namespace APFPaper6.TurnRuleK

open APFPaper6.TurnRule3

variable {K : Type*} [CommRing K]

theorem the_reverse_of_a_product_of_pieces_is_the_product_of_the_reverses_the_other_way_round
    (A B : PieceK K) : padj (pmul A B) = pmul (padj B) (padj A) := by
  ext <;> simp only [padj, pmul, conjK, negK, plusK, minusK, qmulK] <;> ring

theorem the_reverse_of_a_sum_or_a_difference_of_pieces_is_that_of_the_reverses (A B : PieceK K) :
    padj (padd A B) = padd (padj A) (padj B) ∧ padj (pminus A B) = pminus (padj A) (padj B) := by
  constructor <;> (ext <;> simp only [padj, padd, pminus, conjK, negK, plusK, minusK] <;> ring)

theorem the_reverse_of_the_reverse_is_the_piece_and_a_plain_number_is_its_own_reverse
    (A : PieceK K) (n : K) : padj (padj A) = A ∧ padj (pscal n) = pscal n := by
  constructor <;> (ext <;> simp only [padj, pscal, conjK, negK] <;> ring)

theorem a_plain_number_goes_past_every_piece (n : K) (A : PieceK K) :
    pmul (pscal n) A = pmul A (pscal n) := by
  ext <;> simp only [pmul, pscal, plusK, minusK, qmulK] <;> ring

theorem plain_numbers_multiply_and_add_as_numbers (m n : K) :
    pmul (pscal m) (pscal n) = pscal (m * n) ∧ padd (pscal m) (pscal n) = pscal (m + n) := by
  constructor <;> (ext <;> simp only [pmul, padd, pscal, plusK, minusK, qmulK] <;> ring)

theorem two_parts_that_add_to_a_plain_number_and_kill_each_other (E F : PieceK K) (n : K)
    (hsum : E + F = pscal n) (hEF : E * F = 0) (hFE : F * E = 0) :
    E * E = pscal n * E ∧ F * F = pscal n * F ∧ (E - F) * (E - F) = pscal (n * n)
      ∧ E + E = pscal n + (E - F) ∧ F + F = pscal n - (E - F) := by
  have hE : E = pscal n - F := by rw [← hsum]; abel
  have hF : F = pscal n - E := by rw [← hsum]; abel
  have hEE : E * E = pscal n * E := by
    calc E * E = (pscal n - F) * E := by rw [← hE]
      _ = pscal n * E - F * E := sub_mul _ _ _
      _ = pscal n * E := by rw [hFE, sub_zero]
  have hFF : F * F = pscal n * F := by
    calc F * F = (pscal n - E) * F := by rw [← hF]
      _ = pscal n * F - E * F := sub_mul _ _ _
      _ = pscal n * F := by rw [hEF, sub_zero]
  have hnn : pscal n * pscal n = pscal (n * n) := (plain_numbers_multiply_and_add_as_numbers n n).1
  refine ⟨hEE, hFF, ?_, ?_, ?_⟩
  · have e : (E - F) * (E - F) = E * E + F * F - (E * F + F * E) := by
      simp only [mul_sub, sub_mul]
      abel
    rw [e, hEE, hFF, hEF, hFE, add_zero, sub_zero, ← mul_add, hsum, hnn]
  · rw [← hsum]
    abel
  · rw [← hsum]
    abel

theorem a_one_axis_step_that_can_be_undone_is_a_split_followed_by_a_turn_in_place
    (P M : PieceK K) (n : K) (h : UndoneAlongOneAxis P M n) :
    pmul (padd P M) (padj (padd P M)) = pscal n
      ∧ pmul (padj (padd P M)) (padd P M) = pscal n
      ∧ pmul (pmul (padj P) P) (pmul (padj M) M) = pzero
      ∧ pmul (pmul (padj M) M) (pmul (padj P) P) = pzero
      ∧ pmul (pmul (padj P) P) (pmul (padj P) P) = pmul (pscal n) (pmul (padj P) P)
      ∧ pmul (pmul (padj M) M) (pmul (padj M) M) = pmul (pscal n) (pmul (padj M) M)
      ∧ pmul (pscal n) P = pmul (padd P M) (pmul (padj P) P)
      ∧ pmul (pscal n) M = pmul (padd P M) (pmul (padj M) M) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have g1 : P * padj P + M * padj M = pscal n := h1
  have g2 : padj P * P + padj M * M = pscal n := h2
  have g3 : P * padj M = 0 := h3
  have g4 : M * padj P = 0 := h4
  have g5 : padj P * M = 0 := h5
  have g6 : padj M * P = 0 := h6
  have ea : padj (P + M) = padj P + padj M :=
    (the_reverse_of_a_sum_or_a_difference_of_pieces_is_that_of_the_reverses P M).1
  have hEF : padj P * P * (padj M * M) = 0 := by
    have e : padj P * P * (padj M * M) = padj P * (P * padj M) * M := by simp only [mul_assoc]
    rw [e, g3, mul_zero, zero_mul]
  have hFE : padj M * M * (padj P * P) = 0 := by
    have e : padj M * M * (padj P * P) = padj M * (M * padj P) * P := by simp only [mul_assoc]
    rw [e, g4, mul_zero, zero_mul]
  obtain ⟨hEE, hFF, _, _, _⟩ :=
    two_parts_that_add_to_a_plain_number_and_kill_each_other (padj P * P) (padj M * M) n g2 hEF hFE
  have hPP : P * padj P = pscal n - M * padj M := by rw [← g1]; abel
  have hMM : M * padj M = pscal n - P * padj P := by rw [← g1]; abel
  refine ⟨?_, ?_, hEF, hFE, hEE, hFF, ?_, ?_⟩
  · show (P + M) * padj (P + M) = pscal n
    rw [ea]
    have e : (P + M) * (padj P + padj M)
        = (P * padj P + M * padj M) + (P * padj M + M * padj P) := by
      simp only [mul_add, add_mul]
      abel
    rw [e, g1, g3, g4, add_zero, add_zero]
  · show padj (P + M) * (P + M) = pscal n
    rw [ea]
    have e : (padj P + padj M) * (P + M)
        = (padj P * P + padj M * M) + (padj P * M + padj M * P) := by
      simp only [mul_add, add_mul]
      abel
    rw [e, g2, g5, g6, add_zero, add_zero]
  · show pscal n * P = (P + M) * (padj P * P)
    calc pscal n * P = pscal n * P - M * (padj M * P) := by rw [g6, mul_zero, sub_zero]
      _ = (pscal n - M * padj M) * P := by rw [sub_mul, mul_assoc]
      _ = P * padj P * P := by rw [← hPP]
      _ = P * padj P * P + M * padj P * P := by rw [g4, zero_mul, add_zero]
      _ = (P + M) * (padj P * P) := by simp only [add_mul, mul_assoc]
  · show pscal n * M = (P + M) * (padj M * M)
    calc pscal n * M = pscal n * M - P * (padj P * M) := by rw [g5, mul_zero, sub_zero]
      _ = (pscal n - P * padj P) * M := by rw [sub_mul, mul_assoc]
      _ = M * padj M * M := by rw [← hMM]
      _ = P * padj M * M + M * padj M * M := by rw [g3, zero_mul, zero_add]
      _ = (P + M) * (padj M * M) := by simp only [add_mul, mul_assoc]

theorem the_two_parts_of_the_split_are_a_plain_number_plus_and_minus_a_piece_that_is_its_own_reverse
    (P M : PieceK K) (n : K) (h : UndoneAlongOneAxis P M n) :
    padj (pminus (pmul (padj P) P) (pmul (padj M) M)) = pminus (pmul (padj P) P) (pmul (padj M) M)
      ∧ pmul (pminus (pmul (padj P) P) (pmul (padj M) M))
          (pminus (pmul (padj P) P) (pmul (padj M) M)) = pscal (n * n)
      ∧ padd (pmul (padj P) P) (pmul (padj P) P)
          = padd (pscal n) (pminus (pmul (padj P) P) (pmul (padj M) M))
      ∧ padd (pmul (padj M) M) (pmul (padj M) M)
          = pminus (pscal n) (pminus (pmul (padj P) P) (pmul (padj M) M)) := by
  obtain ⟨_, _, hEF, hFE, _, _, _, _⟩ :=
    a_one_axis_step_that_can_be_undone_is_a_split_followed_by_a_turn_in_place P M n h
  obtain ⟨_, _, hD, hE2, hF2⟩ :=
    two_parts_that_add_to_a_plain_number_and_kill_each_other (padj P * P) (padj M * M) n h.2.1
      hEF hFE
  refine ⟨?_, hD, hE2, hF2⟩
  rw [(the_reverse_of_a_sum_or_a_difference_of_pieces_is_that_of_the_reverses _ _).2,
    the_reverse_of_a_product_of_pieces_is_the_product_of_the_reverses_the_other_way_round,
    the_reverse_of_a_product_of_pieces_is_the_product_of_the_reverses_the_other_way_round,
    (the_reverse_of_the_reverse_is_the_piece_and_a_plain_number_is_its_own_reverse P 0).1,
    (the_reverse_of_the_reverse_is_the_piece_and_a_plain_number_is_its_own_reverse M 0).1]

theorem a_piece_that_is_its_own_reverse_has_a_plain_near_side_and_no_first_part_on_the_far_side
    (halve : ∀ t : K, t + t = 0 → t = 0) (D : PieceK K) (h : padj D = D) :
    D.near.x = 0 ∧ D.near.y = 0 ∧ D.near.z = 0 ∧ D.far.r = 0 := by
  have e1 := congrArg (fun A : PieceK K => A.near.x) h
  have e2 := congrArg (fun A : PieceK K => A.near.y) h
  have e3 := congrArg (fun A : PieceK K => A.near.z) h
  have e4 := congrArg (fun A : PieceK K => A.far.r) h
  simp only [padj, conjK, negK] at e1 e2 e3 e4
  refine ⟨halve _ ?_, halve _ ?_, halve _ ?_, halve _ ?_⟩
  · linear_combination -e1
  · linear_combination -e2
  · linear_combination -e3
  · linear_combination -e4

theorem the_square_of_a_piece_that_is_its_own_reverse (D : PieceK K)
    (h1 : D.near.x = 0) (h2 : D.near.y = 0) (h3 : D.near.z = 0) (h4 : D.far.r = 0) :
    pmul D D
      = ⟨⟨D.near.r * D.near.r + (D.far.x * D.far.x + D.far.y * D.far.y + D.far.z * D.far.z),
            0, 0, 0⟩,
          ⟨0, 2 * D.near.r * D.far.x, 2 * D.near.r * D.far.y, 2 * D.near.r * D.far.z⟩⟩ := by
  ext <;> simp only [pmul, plusK, minusK, qmulK, h1, h2, h3, h4] <;> ring

theorem the_split_is_along_a_side_or_is_no_split [NoZeroDivisors K]
    (halve : ∀ t : K, t + t = 0 → t = 0) (D : PieceK K) (n : K)
    (hrev : padj D = D) (hsq : pmul D D = pscal (n * n)) :
    (D.near = ⟨0, 0, 0, 0⟩ ∧ D.far.r = 0
        ∧ D.far.x * D.far.x + D.far.y * D.far.y + D.far.z * D.far.z = n * n)
      ∨ (D.far = ⟨0, 0, 0, 0⟩ ∧ D.near.x = 0 ∧ D.near.y = 0 ∧ D.near.z = 0
        ∧ D.near.r * D.near.r = n * n) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    a_piece_that_is_its_own_reverse_has_a_plain_near_side_and_no_first_part_on_the_far_side
      halve D hrev
  have sq := the_square_of_a_piece_that_is_its_own_reverse D h1 h2 h3 h4
  rw [hsq] at sq
  have er := congrArg (fun A : PieceK K => A.near.r) sq
  have ex := congrArg (fun A : PieceK K => A.far.x) sq
  have ey := congrArg (fun A : PieceK K => A.far.y) sq
  have ez := congrArg (fun A : PieceK K => A.far.z) sq
  simp only [pscal] at er ex ey ez
  by_cases hr : D.near.r = 0
  · left
    refine ⟨NumK.ext hr h1 h2 h3, h4, ?_⟩
    rw [hr] at er
    linear_combination -er
  · right
    have fx : D.far.x = 0 :=
      (mul_eq_zero.mp (halve (D.near.r * D.far.x) (by linear_combination -ex))).resolve_left hr
    have fy : D.far.y = 0 :=
      (mul_eq_zero.mp (halve (D.near.r * D.far.y) (by linear_combination -ey))).resolve_left hr
    have fz : D.far.z = 0 :=
      (mul_eq_zero.mp (halve (D.near.r * D.far.z) (by linear_combination -ez))).resolve_left hr
    refine ⟨NumK.ext h4 fx fy fz, h1, h2, h3, ?_⟩
    rw [fx, fy, fz] at er
    linear_combination -er

theorem a_one_axis_step_that_can_be_undone_and_only_multiplies_at_rest_is_fixed_by_its_split
    (P M : PieceK K) (n m : K) (h : UndoneAlongOneAxis P M n) (hrest : padd P M = pscal m) :
    pmul (pscal m) P = pmul (padj P) P ∧ pmul (pscal m) M = pmul (padj M) M
      ∧ pmul (pscal (2 * m)) P = padd (pscal n) (pminus (pmul (padj P) P) (pmul (padj M) M))
      ∧ pmul (pscal (2 * m)) M = pminus (pscal n) (pminus (pmul (padj P) P) (pmul (padj M) M))
      ∧ m * m = n := by
  obtain ⟨t1, _, _, _, _, _, _, _⟩ :=
    a_one_axis_step_that_can_be_undone_is_a_split_followed_by_a_turn_in_place P M n h
  obtain ⟨_, _, hE2, hF2⟩ :=
    the_two_parts_of_the_split_are_a_plain_number_plus_and_minus_a_piece_that_is_its_own_reverse
      P M n h
  obtain ⟨_, _, _, _, h5, h6⟩ := h
  have g5 : padj P * M = 0 := h5
  have g6 : padj M * P = 0 := h6
  have hV : P + M = pscal m := hrest
  have hVr : padj P + padj M = pscal m := by
    have e := (the_reverse_of_a_sum_or_a_difference_of_pieces_is_that_of_the_reverses P M).1
    have e' : padj (P + M) = padj P + padj M := e
    rw [← e', hV]
    exact (the_reverse_of_the_reverse_is_the_piece_and_a_plain_number_is_its_own_reverse P m).2
  have a1 : pscal m * P = padj P * P := by
    calc pscal m * P = (padj P + padj M) * P := by rw [hVr]
      _ = padj P * P + padj M * P := add_mul _ _ _
      _ = padj P * P := by rw [g6, add_zero]
  have a2 : pscal m * M = padj M * M := by
    calc pscal m * M = (padj P + padj M) * M := by rw [hVr]
      _ = padj P * M + padj M * M := add_mul _ _ _
      _ = padj M * M := by rw [g5, zero_add]
  have two : pscal (2 * m) = pscal m + pscal m := by
    show pscal (2 * m) = padd (pscal m) (pscal m)
    ext <;> simp only [padd, pscal, plusK] <;> ring
  refine ⟨a1, a2, ?_, ?_, ?_⟩
  · show pscal (2 * m) * P = pscal n + (padj P * P - padj M * M)
    rw [two, add_mul, a1]
    exact hE2
  · show pscal (2 * m) * M = pscal n - (padj P * P - padj M * M)
    rw [two, add_mul, a2]
    exact hF2
  · have t : pscal m * padj (pscal m) = pscal n := by
      rw [← hV]
      exact t1
    rw [(the_reverse_of_the_reverse_is_the_piece_and_a_plain_number_is_its_own_reverse P m).2] at t
    have t' : pmul (pscal m) (pscal m) = pscal n := t
    rw [(plain_numbers_multiply_and_add_as_numbers m m).1] at t'
    have e := congrArg (fun A : PieceK K => A.near.r) t'
    simp only [pscal] at e
    exact e

theorem a_turn_between_two_parts_that_kill_each_other_meets_the_condition
    (V V' A B : PieceK K) (m s : K) (hV1 : V * V' = pscal m) (hV2 : V' * V = pscal m)
    (hs : A * A + B * B = pscal s) (hAB : A * B = 0) (hBA : B * A = 0) :
    V * A * (A * V') + V * B * (B * V') = pscal (s * m)
      ∧ A * V' * (V * A) + B * V' * (V * B) = pscal (s * m)
      ∧ V * A * (B * V') = 0 ∧ V * B * (A * V') = 0
      ∧ A * V' * (V * B) = 0 ∧ B * V' * (V * A) = 0 := by
  have c : ∀ (t : K) (X : PieceK K), pscal t * X = X * pscal t :=
    fun t X => a_plain_number_goes_past_every_piece t X
  have pm : ∀ a b : K, (pscal a : PieceK K) * pscal b = pscal (a * b) :=
    fun a b => (plain_numbers_multiply_and_add_as_numbers a b).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : V * A * (A * V') + V * B * (B * V') = V * (A * A + B * B) * V' := by
      simp only [mul_add, add_mul, mul_assoc]
    rw [e, hs, ← c s V, mul_assoc, hV1, pm]
  · have e : A * V' * (V * A) + B * V' * (V * B) = A * (V' * V) * A + B * (V' * V) * B := by
      simp only [mul_assoc]
    have e2 : A * pscal m * A + B * pscal m * B = pscal m * (A * A + B * B) := by
      rw [← c m A, ← c m B]
      simp only [mul_add, mul_assoc]
    rw [e, hV2, e2, hs, pm, mul_comm m s]
  · have e : V * A * (B * V') = V * (A * B) * V' := by simp only [mul_assoc]
    rw [e, hAB, mul_zero, zero_mul]
  · have e : V * B * (A * V') = V * (B * A) * V' := by simp only [mul_assoc]
    rw [e, hBA, mul_zero, zero_mul]
  · have e : A * V' * (V * B) = A * (V' * V) * B := by simp only [mul_assoc]
    rw [e, hV2, ← c m A, mul_assoc, hAB, mul_zero]
  · have e : B * V' * (V * A) = B * (V' * V) * A := by simp only [mul_assoc]
    rw [e, hV2, ← c m B, mul_assoc, hBA, mul_zero]

theorem a_turn_in_place_after_a_split_along_a_side_can_be_undone
    (V D : PieceK K) (m k : K)
    (hV1 : pmul V (padj V) = pscal m) (hV2 : pmul (padj V) V = pscal m)
    (hD : padj D = D) (hDD : pmul D D = pscal (k * k)) :
    UndoneAlongOneAxis (pmul V (padd (pscal k) D)) (pmul V (pminus (pscal k) D))
      (4 * k * k * m) := by
  have c : pscal k * D = D * pscal k := a_plain_number_goes_past_every_piece k D
  have hcc : (pscal k : PieceK K) * pscal k = pscal (k * k) :=
    (plain_numbers_multiply_and_add_as_numbers k k).1
  have hDD' : D * D = pscal (k * k) := hDD
  have rc : padj (pscal k : PieceK K) = pscal k :=
    (the_reverse_of_the_reverse_is_the_piece_and_a_plain_number_is_its_own_reverse D k).2
  have rA : padj (pscal k + D) = pscal k + D := by
    have e : padj (pscal k + D) = padj (pscal k) + padj D :=
      (the_reverse_of_a_sum_or_a_difference_of_pieces_is_that_of_the_reverses _ _).1
    rw [e, rc, hD]
  have rB : padj (pscal k - D) = pscal k - D := by
    have e : padj (pscal k - D) = padj (pscal k) - padj D :=
      (the_reverse_of_a_sum_or_a_difference_of_pieces_is_that_of_the_reverses _ _).2
    rw [e, rc, hD]
  have hAB : (pscal k + D) * (pscal k - D) = 0 := by
    have e : (pscal k + D) * (pscal k - D)
        = pscal k * pscal k - D * D + (D * pscal k - pscal k * D) := by
      simp only [add_mul, mul_sub]
      abel
    rw [e, c, sub_self, add_zero, hcc, hDD', sub_self]
  have hBA : (pscal k - D) * (pscal k + D) = 0 := by
    have e : (pscal k - D) * (pscal k + D)
        = pscal k * pscal k - D * D + (pscal k * D - D * pscal k) := by
      simp only [sub_mul, mul_add]
      abel
    rw [e, c, sub_self, add_zero, hcc, hDD', sub_self]
  have hs : (pscal k + D) * (pscal k + D) + (pscal k - D) * (pscal k - D)
      = pscal (4 * k * k) := by
    have e : (pscal k + D) * (pscal k + D) + (pscal k - D) * (pscal k - D)
        = (pscal k * pscal k + pscal k * pscal k) + (D * D + D * D) := by
      simp only [add_mul, mul_add, sub_mul, mul_sub]
      abel
    rw [e, hcc, hDD']
    show padd (padd (pscal (k * k)) (pscal (k * k))) (padd (pscal (k * k)) (pscal (k * k)))
      = pscal (4 * k * k)
    ext <;> simp only [padd, pscal, plusK] <;> ring
  have rm : ∀ X Y : PieceK K, padj (X * Y) = padj Y * padj X :=
    fun X Y => the_reverse_of_a_product_of_pieces_is_the_product_of_the_reverses_the_other_way_round X Y
  have eP : padj (V * (pscal k + D)) = (pscal k + D) * padj V := by rw [rm, rA]
  have eM : padj (V * (pscal k - D)) = (pscal k - D) * padj V := by rw [rm, rB]
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ :=
    a_turn_between_two_parts_that_kill_each_other_meets_the_condition V (padj V)
      (pscal k + D) (pscal k - D) m (4 * k * k) hV1 hV2 hs hAB hBA
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show V * (pscal k + D) * padj (V * (pscal k + D))
        + V * (pscal k - D) * padj (V * (pscal k - D)) = pscal (4 * k * k * m)
    rw [eP, eM]
    exact u1
  · show padj (V * (pscal k + D)) * (V * (pscal k + D))
        + padj (V * (pscal k - D)) * (V * (pscal k - D)) = pscal (4 * k * k * m)
    rw [eP, eM]
    exact u2
  · show V * (pscal k + D) * padj (V * (pscal k - D)) = 0
    rw [eM]
    exact u3
  · show V * (pscal k - D) * padj (V * (pscal k + D)) = 0
    rw [eP]
    exact u4
  · show padj (V * (pscal k + D)) * (V * (pscal k - D)) = 0
    rw [eP]
    exact u5
  · show padj (V * (pscal k - D)) * (V * (pscal k + D)) = 0
    rw [eM]
    exact u6

theorem a_hop_back_and_a_hop_on_undo_each_other (a : ℕ) (x : V3) :
    hopOn a (hopBack a x) = x ∧ hopBack a (hopOn a x) = x := by
  rcases a with _ | _ | a
  · constructor
    · refine V3.ext ?_ rfl rfl
      show x.x - 1 + 1 = x.x
      ring
    · refine V3.ext ?_ rfl rfl
      show x.x + 1 - 1 = x.x
      ring
  · constructor
    · refine V3.ext rfl ?_ rfl
      show x.y - 1 + 1 = x.y
      ring
    · refine V3.ext rfl ?_ rfl
      show x.y + 1 - 1 = x.y
      ring
  · constructor
    · refine V3.ext rfl rfl ?_
      show x.z - 1 + 1 = x.z
      ring
    · refine V3.ext rfl rfl ?_
      show x.z + 1 - 1 = x.z
      ring

theorem what_a_sum_of_pieces_nothing_and_a_plain_number_do_to_a_number
    (A B : PieceK K) (n : K) (q : NumK K) :
    pact (padd A B) q = plusK (pact A q) (pact B q) ∧ pact pzero q = ⟨0, 0, 0, 0⟩
      ∧ pact (pscal n) q = scaleK n q := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext <;> simp only [pact, padd, pzero, pscal, plusK, scaleK, qmulK] <;> ring)

theorem a_one_axis_step_that_meets_the_condition_is_undone_by_the_step_of_the_reversed_pieces
    (a : ℕ) (P M : PieceK K) (n : K) (h : UndoneAlongOneAxis P M n) (Q : V3 → NumK K) (x : V3) :
    oneAxisStep a (padj M) (padj P) (oneAxisStep a P M Q) x = scaleK n (Q x) := by
  obtain ⟨_, h2, _, _, h5, h6⟩ := h
  obtain ⟨e1, e2⟩ := a_hop_back_and_a_hop_on_undo_each_other a x
  have z : ∀ q : NumK K, pact pzero q = ⟨0, 0, 0, 0⟩ := fun q =>
    (what_a_sum_of_pieces_nothing_and_a_plain_number_do_to_a_number pzero pzero n q).2.1
  have s : plusK (pact (pmul (padj P) P) (Q x)) (pact (pmul (padj M) M) (Q x)) = scaleK n (Q x) := by
    rw [← (what_a_sum_of_pieces_nothing_and_a_plain_number_do_to_a_number _ _ n (Q x)).1, h2]
    exact (what_a_sum_of_pieces_nothing_and_a_plain_number_do_to_a_number pzero pzero n (Q x)).2.2
  rw [← s]
  simp only [oneAxisStep, e1, e2, a_piece_acts_on_a_sum_part_by_part,
    ← one_piece_after_another_acts_as_their_product, h5, h6, z]
  ext <;> simp only [plusK] <;> ring

theorem a_record_of_the_rule_is_a_step_along_one_axis (a : ℕ) (Q : V3 → NumK K) (x : V3) :
    recordK a Q x = oneAxisStep a (halfPiece a true) (halfPiece a false) Q x :=
  a_record_is_two_pieces a Q x

theorem a_record_of_the_rule_on_file_can_be_undone_only_doubles_at_rest_and_splits_along_its_axis :
    (UndoneAlongOneAxis (halfPiece 0 true : PieceK K) (halfPiece 0 false) 4
        ∧ padd (halfPiece 0 true : PieceK K) (halfPiece 0 false) = pscal 2
        ∧ pminus (pmul (padj (halfPiece 0 true : PieceK K)) (halfPiece 0 true))
            (pmul (padj (halfPiece 0 false)) (halfPiece 0 false))
          = ⟨⟨0, 0, 0, 0⟩, scaleK (-4) (unitK 0)⟩)
      ∧ (UndoneAlongOneAxis (halfPiece 1 true : PieceK K) (halfPiece 1 false) 4
        ∧ padd (halfPiece 1 true : PieceK K) (halfPiece 1 false) = pscal 2
        ∧ pminus (pmul (padj (halfPiece 1 true : PieceK K)) (halfPiece 1 true))
            (pmul (padj (halfPiece 1 false)) (halfPiece 1 false))
          = ⟨⟨0, 0, 0, 0⟩, scaleK (-4) (unitK 1)⟩)
      ∧ (UndoneAlongOneAxis (halfPiece 2 true : PieceK K) (halfPiece 2 false) 4
        ∧ padd (halfPiece 2 true : PieceK K) (halfPiece 2 false) = pscal 2
        ∧ pminus (pmul (padj (halfPiece 2 true : PieceK K)) (halfPiece 2 true))
            (pmul (padj (halfPiece 2 false)) (halfPiece 2 false))
          = ⟨⟨0, 0, 0, 0⟩, scaleK (-4) (unitK 2)⟩) := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩,
    ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩ <;>
    (ext <;>
      simp only [halfPiece, unitK, pmul, padj, padd, pminus, pscal, pzero, conjK, negK, plusK,
        minusK, scaleK, qmulK] <;>
      ring)

end APFPaper6.TurnRuleK
