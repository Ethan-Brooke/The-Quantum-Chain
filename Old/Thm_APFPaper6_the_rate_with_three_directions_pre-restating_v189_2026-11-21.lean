/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_rate_with_three_directions
title: With three directions of space the turn rule spreads at a rate and round: the total of the squared reading in closed form from any place and heading; over the six headings it is the squared length of the reading's direction times a quantity that grows as the square of the number of records; the square of the rate is a ninth of the square of the hop rate
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_TurnRule3Headings; Def_APFPaper6_TurnRule3;
 Thm_APFPaper6_the_turn_rule_with_three_directions (pass 61: the corner forced; five ways on; the rate
 then by machine only). Thm_APFPaper6_the_turn_rule_on_a_grid (pass 60: the same with two directions, a
 quarter of the square). The author's rulings of 2026-11-19, 05:17 HST and 07:30 HST, on which the rule
 rests together with two things supplied (see NOTE_derivation_pass_61).
consumes_inputs: none. The closed form was found by machine and is proved here.
statement: (turn6_count) the total of the numbers of the ways of t records is 5 to the t, with nothing in
 the other three parts. (turn6_spread_formula) twenty-seven times each of the four parts of the total of
 the squared reading along p, from any place and heading, in closed form: the first part from the reading
 at the place, the reading along the heading, and the squared length of p; the other three along the
 cross product of p with the heading. (turn6_spread_over_the_six_headings) from the start, added over the
 six headings: twenty-seven times the first part is twice the squared length of p times (5 to the t times
 (9 t squared + 12 t + 5), less 5 or plus 5 as t is even or odd), and the other three parts are nothing.
 (the_turn6_spread_is_round) so two directions of the same squared length have the same spread.
reading: divided by the total, six times 5 to the t, the spread along a unit direction is t squared over
 9, and four t over 27, and a little. It grows as the square of the number of records. The square of the
 rate is a ninth: a third of a hop a record. With two directions it was a quarter (pass 60), and with one
 the cone is the hops. So the rate is one over the number of directions, now typed for two and three.
not_claimed: that this is the ledger's rule; that a way's number has four whole parts; that this
 definition and the frame form of pass 61 give the same totals (not typed); the spread of the weight;
 the speed of light.
-/
import Definitions.Def_APFPaper6_TurnRule3Headings
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem turn6_count (t : ℕ) (a : V3) (h : Heading) :
    turnTotal6 t (fun _ => 1) a h = ⟨5 ^ t, 0, 0, 0⟩ := by
  induction t generalizing a h with
  | zero => simp [turnTotal6]
  | succ k ih =>
    cases h <;>
      · simp only [turnTotal6, ih]
        unfold plus5 qmul
        ext <;> dsimp only <;> ring

/-- The total of the squared reading, from any place and heading, in closed form. -/
theorem turn6_spread_formula (t : ℕ) (p a : V3) (h : Heading) :
    27 * (turnTotal6 t (fun v => (dot p v) ^ 2) a h).r =
        27 * 5 ^ t * (dot p a) ^ 2 +
          (5 ^ t * (18 * t - 6) + 6 * (-1) ^ t) * dot p a * dot p (headVec h) +
          (5 ^ t * (3 * t ^ 2 + 2 * t + 1) + (-1) ^ t * (4 * t - 1)) * dot p (headVec h) ^ 2 +
          (5 ^ t * (3 * t ^ 2 + 5 * t + 2) - (-1) ^ t * (2 * t + 2)) *
            (dot p p - dot p (headVec h) ^ 2) ∧
      27 * (turnTotal6 t (fun v => (dot p v) ^ 2) a h).x =
        ((5 ^ t * (-18 * t - 3) + 3 * (-1) ^ t) * dot p a +
          (5 ^ t * (3 * t - 2) + (-1) ^ t * (3 * t + 2)) * dot p (headVec h)) *
            (cross p (headVec h)).x ∧
      27 * (turnTotal6 t (fun v => (dot p v) ^ 2) a h).y =
        ((5 ^ t * (-18 * t - 3) + 3 * (-1) ^ t) * dot p a +
          (5 ^ t * (3 * t - 2) + (-1) ^ t * (3 * t + 2)) * dot p (headVec h)) *
            (cross p (headVec h)).y ∧
      27 * (turnTotal6 t (fun v => (dot p v) ^ 2) a h).z =
        ((5 ^ t * (-18 * t - 3) + 3 * (-1) ^ t) * dot p a +
          (5 ^ t * (3 * t - 2) + (-1) ^ t * (3 * t + 2)) * dot p (headVec h)) *
            (cross p (headVec h)).z := by
  induction t generalizing a h with
  | zero =>
    simp only [turnTotal6]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring
  | succ k ih =>
    cases h
    · obtain ⟨s_r, s_x, s_y, s_z⟩ := ih ⟨a.x + 1, a.y, a.z⟩ Heading.px
      obtain ⟨c0_r, c0_x, c0_y, c0_z⟩ := ih ⟨a.x, a.y + 1, a.z⟩ Heading.py
      obtain ⟨c1_r, c1_x, c1_y, c1_z⟩ := ih ⟨a.x, a.y - 1, a.z⟩ Heading.my
      obtain ⟨c2_r, c2_x, c2_y, c2_z⟩ := ih ⟨a.x, a.y, a.z + 1⟩ Heading.pz
      obtain ⟨c3_r, c3_x, c3_y, c3_z⟩ := ih ⟨a.x, a.y, a.z - 1⟩ Heading.mz
      simp only [turnTotal6, plus5, qmul, headVec, dot, cross] at s_r s_x s_y s_z c0_r c0_x c0_y c0_z c1_r c1_x c1_y c1_z c2_r c2_x c2_y c2_z c3_r c3_x c3_y c3_z ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · push_cast
        linear_combination s_r + c0_r - c0_z + c1_r + c1_z + c2_r + c2_y + c3_r - c3_y
      · push_cast
        linear_combination s_x + c0_x + c0_y + c1_x - c1_y + c2_x + c2_z + c3_x - c3_z
      · push_cast
        linear_combination s_y - c0_x + c0_y + c1_x + c1_y - c2_r + c2_y + c3_r + c3_y
      · push_cast
        linear_combination s_z + c0_r + c0_z - c1_r + c1_z - c2_x + c2_z + c3_x + c3_z
    · obtain ⟨s_r, s_x, s_y, s_z⟩ := ih ⟨a.x - 1, a.y, a.z⟩ Heading.mx
      obtain ⟨c0_r, c0_x, c0_y, c0_z⟩ := ih ⟨a.x, a.y + 1, a.z⟩ Heading.py
      obtain ⟨c1_r, c1_x, c1_y, c1_z⟩ := ih ⟨a.x, a.y - 1, a.z⟩ Heading.my
      obtain ⟨c2_r, c2_x, c2_y, c2_z⟩ := ih ⟨a.x, a.y, a.z + 1⟩ Heading.pz
      obtain ⟨c3_r, c3_x, c3_y, c3_z⟩ := ih ⟨a.x, a.y, a.z - 1⟩ Heading.mz
      simp only [turnTotal6, plus5, qmul, headVec, dot, cross] at s_r s_x s_y s_z c0_r c0_x c0_y c0_z c1_r c1_x c1_y c1_z c2_r c2_x c2_y c2_z c3_r c3_x c3_y c3_z ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · push_cast
        linear_combination s_r + c0_r + c0_z + c1_r - c1_z + c2_r - c2_y + c3_r + c3_y
      · push_cast
        linear_combination s_x + c0_x - c0_y + c1_x + c1_y + c2_x - c2_z + c3_x + c3_z
      · push_cast
        linear_combination s_y + c0_x + c0_y - c1_x + c1_y + c2_r + c2_y - c3_r + c3_y
      · push_cast
        linear_combination s_z - c0_r + c0_z + c1_r + c1_z + c2_x + c2_z - c3_x + c3_z
    · obtain ⟨s_r, s_x, s_y, s_z⟩ := ih ⟨a.x, a.y + 1, a.z⟩ Heading.py
      obtain ⟨c0_r, c0_x, c0_y, c0_z⟩ := ih ⟨a.x + 1, a.y, a.z⟩ Heading.px
      obtain ⟨c1_r, c1_x, c1_y, c1_z⟩ := ih ⟨a.x - 1, a.y, a.z⟩ Heading.mx
      obtain ⟨c2_r, c2_x, c2_y, c2_z⟩ := ih ⟨a.x, a.y, a.z + 1⟩ Heading.pz
      obtain ⟨c3_r, c3_x, c3_y, c3_z⟩ := ih ⟨a.x, a.y, a.z - 1⟩ Heading.mz
      simp only [turnTotal6, plus5, qmul, headVec, dot, cross] at s_r s_x s_y s_z c0_r c0_x c0_y c0_z c1_r c1_x c1_y c1_z c2_r c2_x c2_y c2_z c3_r c3_x c3_y c3_z ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · push_cast
        linear_combination s_r + c0_r + c0_z + c1_r - c1_z + c2_r - c2_x + c3_r + c3_x
      · push_cast
        linear_combination s_x + c0_x - c0_y + c1_x + c1_y + c2_r + c2_x - c3_r + c3_x
      · push_cast
        linear_combination s_y + c0_x + c0_y - c1_x + c1_y + c2_y + c2_z + c3_y - c3_z
      · push_cast
        linear_combination s_z - c0_r + c0_z + c1_r + c1_z - c2_y + c2_z + c3_y + c3_z
    · obtain ⟨s_r, s_x, s_y, s_z⟩ := ih ⟨a.x, a.y - 1, a.z⟩ Heading.my
      obtain ⟨c0_r, c0_x, c0_y, c0_z⟩ := ih ⟨a.x + 1, a.y, a.z⟩ Heading.px
      obtain ⟨c1_r, c1_x, c1_y, c1_z⟩ := ih ⟨a.x - 1, a.y, a.z⟩ Heading.mx
      obtain ⟨c2_r, c2_x, c2_y, c2_z⟩ := ih ⟨a.x, a.y, a.z + 1⟩ Heading.pz
      obtain ⟨c3_r, c3_x, c3_y, c3_z⟩ := ih ⟨a.x, a.y, a.z - 1⟩ Heading.mz
      simp only [turnTotal6, plus5, qmul, headVec, dot, cross] at s_r s_x s_y s_z c0_r c0_x c0_y c0_z c1_r c1_x c1_y c1_z c2_r c2_x c2_y c2_z c3_r c3_x c3_y c3_z ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · push_cast
        linear_combination s_r + c0_r - c0_z + c1_r + c1_z + c2_r + c2_x + c3_r - c3_x
      · push_cast
        linear_combination s_x + c0_x + c0_y + c1_x - c1_y - c2_r + c2_x + c3_r + c3_x
      · push_cast
        linear_combination s_y - c0_x + c0_y + c1_x + c1_y + c2_y - c2_z + c3_y + c3_z
      · push_cast
        linear_combination s_z + c0_r + c0_z - c1_r + c1_z + c2_y + c2_z - c3_y + c3_z
    · obtain ⟨s_r, s_x, s_y, s_z⟩ := ih ⟨a.x, a.y, a.z + 1⟩ Heading.pz
      obtain ⟨c0_r, c0_x, c0_y, c0_z⟩ := ih ⟨a.x + 1, a.y, a.z⟩ Heading.px
      obtain ⟨c1_r, c1_x, c1_y, c1_z⟩ := ih ⟨a.x - 1, a.y, a.z⟩ Heading.mx
      obtain ⟨c2_r, c2_x, c2_y, c2_z⟩ := ih ⟨a.x, a.y + 1, a.z⟩ Heading.py
      obtain ⟨c3_r, c3_x, c3_y, c3_z⟩ := ih ⟨a.x, a.y - 1, a.z⟩ Heading.my
      simp only [turnTotal6, plus5, qmul, headVec, dot, cross] at s_r s_x s_y s_z c0_r c0_x c0_y c0_z c1_r c1_x c1_y c1_z c2_r c2_x c2_y c2_z c3_r c3_x c3_y c3_z ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · push_cast
        linear_combination s_r + c0_r - c0_y + c1_r + c1_y + c2_r + c2_x + c3_r - c3_x
      · push_cast
        linear_combination s_x + c0_x - c0_z + c1_x + c1_z - c2_r + c2_x + c3_r + c3_x
      · push_cast
        linear_combination s_y + c0_r + c0_y - c1_r + c1_y + c2_y - c2_z + c3_y + c3_z
      · push_cast
        linear_combination s_z + c0_x + c0_z - c1_x + c1_z + c2_y + c2_z - c3_y + c3_z
    · obtain ⟨s_r, s_x, s_y, s_z⟩ := ih ⟨a.x, a.y, a.z - 1⟩ Heading.mz
      obtain ⟨c0_r, c0_x, c0_y, c0_z⟩ := ih ⟨a.x + 1, a.y, a.z⟩ Heading.px
      obtain ⟨c1_r, c1_x, c1_y, c1_z⟩ := ih ⟨a.x - 1, a.y, a.z⟩ Heading.mx
      obtain ⟨c2_r, c2_x, c2_y, c2_z⟩ := ih ⟨a.x, a.y + 1, a.z⟩ Heading.py
      obtain ⟨c3_r, c3_x, c3_y, c3_z⟩ := ih ⟨a.x, a.y - 1, a.z⟩ Heading.my
      simp only [turnTotal6, plus5, qmul, headVec, dot, cross] at s_r s_x s_y s_z c0_r c0_x c0_y c0_z c1_r c1_x c1_y c1_z c2_r c2_x c2_y c2_z c3_r c3_x c3_y c3_z ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · push_cast
        linear_combination s_r + c0_r + c0_y + c1_r - c1_y + c2_r - c2_x + c3_r + c3_x
      · push_cast
        linear_combination s_x + c0_x + c0_z + c1_x - c1_z + c2_r + c2_x - c3_r + c3_x
      · push_cast
        linear_combination s_y - c0_r + c0_y + c1_r + c1_y + c2_y + c2_z + c3_y - c3_z
      · push_cast
        linear_combination s_z - c0_x + c0_z + c1_x + c1_z - c2_y + c2_z + c3_y + c3_z

/-- From the start, over the six headings: the spread with three directions of space. -/
theorem turn6_spread_over_the_six_headings (t : ℕ) (p : V3) :
    27 * ((turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.px).r +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.mx).r +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.py).r +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.my).r +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.pz).r +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.mz).r) =
        2 * dot p p * (5 ^ t * (9 * t ^ 2 + 12 * t + 5) - 5 * (-1) ^ t) ∧
      (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.px).x +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.mx).x +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.py).x +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.my).x +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.pz).x +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.mz).x = 0 ∧
      (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.px).y +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.mx).y +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.py).y +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.my).y +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.pz).y +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.mz).y = 0 ∧
      (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.px).z +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.mx).z +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.py).z +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.my).z +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.pz).z +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.mz).z = 0 := by
  obtain ⟨a_r, a_x, a_y, a_z⟩ := turn6_spread_formula t p ⟨0, 0, 0⟩ Heading.px
  obtain ⟨b_r, b_x, b_y, b_z⟩ := turn6_spread_formula t p ⟨0, 0, 0⟩ Heading.mx
  obtain ⟨c_r, c_x, c_y, c_z⟩ := turn6_spread_formula t p ⟨0, 0, 0⟩ Heading.py
  obtain ⟨d_r, d_x, d_y, d_z⟩ := turn6_spread_formula t p ⟨0, 0, 0⟩ Heading.my
  obtain ⟨e_r, e_x, e_y, e_z⟩ := turn6_spread_formula t p ⟨0, 0, 0⟩ Heading.pz
  obtain ⟨f_r, f_x, f_y, f_z⟩ := turn6_spread_formula t p ⟨0, 0, 0⟩ Heading.mz
  simp only [headVec, dot, cross] at a_r a_x a_y a_z b_r b_x b_y b_z c_r c_x c_y c_z d_r d_x d_y d_z e_r e_x e_y e_z f_r f_x f_y f_z ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination a_r + b_r + c_r + d_r + e_r + f_r
  · apply mul_left_cancel₀ (show (27 : ℤ) ≠ 0 by norm_num)
    linear_combination a_x + b_x + c_x + d_x + e_x + f_x
  · apply mul_left_cancel₀ (show (27 : ℤ) ≠ 0 by norm_num)
    linear_combination a_y + b_y + c_y + d_y + e_y + f_y
  · apply mul_left_cancel₀ (show (27 : ℤ) ≠ 0 by norm_num)
    linear_combination a_z + b_z + c_z + d_z + e_z + f_z

theorem the_turn6_spread_is_round (t : ℕ) (p q : V3) (h : dot p p = dot q q) :
    (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.px).r +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.mx).r +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.py).r +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.my).r +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.pz).r +
        (turnTotal6 t (fun v => (dot p v) ^ 2) ⟨0, 0, 0⟩ Heading.mz).r = (turnTotal6 t (fun v => (dot q v) ^ 2) ⟨0, 0, 0⟩ Heading.px).r +
        (turnTotal6 t (fun v => (dot q v) ^ 2) ⟨0, 0, 0⟩ Heading.mx).r +
        (turnTotal6 t (fun v => (dot q v) ^ 2) ⟨0, 0, 0⟩ Heading.py).r +
        (turnTotal6 t (fun v => (dot q v) ^ 2) ⟨0, 0, 0⟩ Heading.my).r +
        (turnTotal6 t (fun v => (dot q v) ^ 2) ⟨0, 0, 0⟩ Heading.pz).r +
        (turnTotal6 t (fun v => (dot q v) ^ 2) ⟨0, 0, 0⟩ Heading.mz).r := by
  have h1 := (turn6_spread_over_the_six_headings t p).1
  have h2 := (turn6_spread_over_the_six_headings t q).1
  rw [h] at h1
  linarith

end APFPaper6.TurnRule3
