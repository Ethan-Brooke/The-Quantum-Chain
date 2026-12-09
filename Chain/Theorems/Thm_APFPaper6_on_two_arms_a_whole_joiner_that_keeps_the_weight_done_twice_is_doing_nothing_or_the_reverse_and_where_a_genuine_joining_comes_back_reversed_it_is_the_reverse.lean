/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-04; not gated, not reviewed)
name: APFPaper6_on_two_arms_a_whole_joiner_that_keeps_the_weight_done_twice_is_doing_nothing_or_the_reverse_and_where_a_genuine_joining_comes_back_reversed_it_is_the_reverse
title: On two arms, a whole joiner that keeps the weight, done twice, is doing nothing or the reverse; and where a genuine joining of the two hands, taken twice or four times, comes back reversed, the joiner done twice is the reverse
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 4 December, 08:51 Pacific: "We have to derive the answer", to
 this seat's question whether the joiner counts as turning a held side over. A direction; not a ruling. The
 rulings used, as recorded: 19 November 05:17 HST, a way once fully round counts as its reverse where two ways
 meet; 20 November 17:50 and 18:10 HST, a turn in place is a hold when it rearranges the context's own
 distinctions, for the grid the turns of its six headings; 20 November 21:31 HST, the turn that joins the two
 hands is a hold, and by that record it is one of the grid's own: the quarter turn of the headings or the half
 turn. Pass 77's joining: c times doing nothing plus s times the joiner, c and s whole. Sib's derivation of
 07:56: a joiner goes with the common knock and turns the knock of the side round. Sib's knock of the side on
 two arms, (a1, a2) to (-a2, a1). This seat's reply of 08:52: cpart's two arms.
status: Theorems of whole-number arithmetic on two-by-two tables of Gaussian whole numbers. The readings are
 the hypotheses: a way's number read as two arms (cpart); the joiner a whole table; "keeps the weight" as the
 table's conjugate transpose after it being doing nothing; a joining as c times doing nothing plus s times the
 joiner with c and s whole and s not nought. How the rulings enter is by hand, in the note.
statement: in words.
 1. A table that turns the knock of the side round has the shape (p, q; q, -p).
 2. Such a table done twice is one number times doing nothing: p squared plus q squared.
 3. If it also keeps the weight, the squares of its four whole parts add to one.
 4. So, done twice, it is doing nothing or the reverse.
 5. And it is no whole mix of doing nothing: a whole multiple of doing nothing plus a whole multiple of it is a
    whole multiple of doing nothing only when the second multiple is nought.
 6. In any ring, a joining c plus s J, where J done twice is e times doing nothing, taken twice is
    c c plus e s s times doing nothing, plus 2 c s times J.
 7. Where a genuine joining taken twice is a negative multiple of doing nothing, the joiner done twice is the
    reverse, and the joining is the bare joiner (c nought).
 8. Where a joining taken four times is a negative multiple of doing nothing, the joiner done twice is
    the reverse, and c is s or minus s: the eighth turn.
 9. Controls: the joiner (i, 0; 0, -i) is whole, keeps the weight, turns the knock of the side round, and done
    twice is the reverse; with c and s one, four times it is minus four. The joiner (1, 0; 0, -1) is all that
    too, but done twice is doing nothing, and no genuine joining through it comes back reversed in two or four.
 10. Where a mix with both numbers not nought, taken four times, is any whole multiple of doing nothing at all,
    the joiner done twice is the reverse, c is s or minus s, and the multiple is negative.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace APFPaper6.WholeJoinerOnTwoArms

open Matrix

/-- 1. A table that turns the knock of the side round has the shape (p, q; q, -p). -/
theorem a_table_that_turns_the_knock_of_the_side_round_has_the_shape_p_q_q_minus_p
    (J : Matrix (Fin 2) (Fin 2) GaussianInt)
    (h : J * !![0, -1; 1, 0] = -(!![0, -1; 1, 0] * J)) :
    ∃ p q : GaussianInt, J = !![p, q; q, -p] := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] at h00 h01
  refine ⟨J 0 0, J 0 1, ?_⟩
  funext i j
  fin_cases i <;> fin_cases j <;> simp <;>
    first
    | rfl
    | linear_combination h00
    | linear_combination -h00
    | linear_combination h01
    | linear_combination -h01

/-- 2. Such a table done twice is one number times doing nothing. -/
theorem such_a_table_done_twice_is_one_number_times_doing_nothing (p q : GaussianInt) :
    !![p, q; q, -p] * !![p, q; q, -p] = (p * p + q * q) • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) := by
  rw [Matrix.mul_fin_two]
  funext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- 3. If it also keeps the weight, the squares of its four whole parts add to one. -/
theorem if_it_keeps_the_weight_the_squares_of_its_four_whole_parts_add_to_one (p q : GaussianInt)
    (hw : (!![p, q; q, -p]).conjTranspose * !![p, q; q, -p] = 1) :
    p.re ^ 2 + p.im ^ 2 + q.re ^ 2 + q.im ^ 2 = 1 := by
  have h00 := congrFun (congrFun hw 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at h00
  have hr := congrArg Zsqrtd.re h00
  simp [Zsqrtd.re_mul] at hr
  linear_combination hr

/-- 4. So, done twice, it is doing nothing or the reverse. -/
theorem so_done_twice_it_is_doing_nothing_or_the_reverse (p q : GaussianInt)
    (hw : (!![p, q; q, -p]).conjTranspose * !![p, q; q, -p] = 1) :
    !![p, q; q, -p] * !![p, q; q, -p] = (1 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) ∨
      !![p, q; q, -p] * !![p, q; q, -p] = (-1 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) := by
  have h1 := if_it_keeps_the_weight_the_squares_of_its_four_whole_parts_add_to_one p q hw
  rw [such_a_table_done_twice_is_one_number_times_doing_nothing]
  have hre : (p * p + q * q).re = p.re * p.re - p.im * p.im + (q.re * q.re - q.im * q.im) := by
    simp [Zsqrtd.re_mul]; ring
  have him : (p * p + q * q).im = 2 * p.re * p.im + 2 * q.re * q.im := by
    simp [Zsqrtd.im_mul]; ring
  have key : p * p + q * q = 1 ∨ p * p + q * q = -1 := by
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    simp only at h1 hre him
    have ha : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d],
      by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]⟩
    have hb : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d],
      by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]⟩
    have hc : -1 ≤ c ∧ c ≤ 1 := ⟨by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d],
      by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]⟩
    have hd : -1 ≤ d ∧ d ≤ 1 := ⟨by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c],
      by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]⟩
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    obtain ⟨hc1, hc2⟩ := hc
    obtain ⟨hd1, hd2⟩ := hd
    interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
      first
      | decide
      | (exfalso; norm_num at h1)
  rcases key with k | k
  · left
    rw [k]
    funext i j
    fin_cases i <;> fin_cases j <;> simp
  · right
    rw [k]
    funext i j
    fin_cases i <;> fin_cases j <;> simp

/-- 5. A whole multiple of doing nothing plus a whole multiple of such a table is a whole multiple of doing
nothing only when the second multiple is nought, and then the first is the third. -/
theorem it_is_no_whole_mix_of_doing_nothing (p q : GaussianInt)
    (hw : (!![p, q; q, -p]).conjTranspose * !![p, q; q, -p] = 1) (x y z : ℤ)
    (hxyz : x • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) + y • !![p, q; q, -p] =
      z • (1 : Matrix (Fin 2) (Fin 2) GaussianInt)) : y = 0 ∧ x = z := by
  have h1 := if_it_keeps_the_weight_the_squares_of_its_four_whole_parts_add_to_one p q hw
  have e00 := congrFun (congrFun hxyz 0) 0
  have e01 := congrFun (congrFun hxyz 0) 1
  have e11 := congrFun (congrFun hxyz 1) 1
  simp only [Matrix.add_apply, Matrix.smul_apply] at e00 e01 e11
  simp [zsmul_eq_mul] at e00 e01 e11
  have hyp : (y : GaussianInt) * p = 0 := by
    have h2 : (2 : GaussianInt) * ((y : GaussianInt) * p) = 0 := by linear_combination e00 - e11
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 (by decide)
    · exact h3
  have hy : y = 0 := by
    by_contra hy
    have hp : p = 0 := by
      rcases mul_eq_zero.mp hyp with h2 | h2
      · exfalso
        apply hy
        have h3 := congrArg Zsqrtd.re h2
        simpa using h3
      · exact h2
    have hq : q = 0 := e01.resolve_left hy
    rw [hp, hq] at h1
    norm_num at h1
  refine ⟨hy, ?_⟩
  rw [hy] at e00
  have h4 := congrArg Zsqrtd.re e00
  simpa using h4

/-- 6. In any ring, a joining c plus s J, where J done twice is e times doing nothing, taken twice. -/
theorem a_joining_taken_twice {A : Type*} [Ring A] (J : A) (e c s : ℤ) (hJ : J * J = e • (1 : A)) :
    (c • (1 : A) + s • J) * (c • (1 : A) + s • J) =
      (c * c + e * (s * s)) • (1 : A) + (2 * c * s) • J := by
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hJ, smul_smul]
  module

/-- 7. Where a genuine joining taken twice is a negative multiple of doing nothing, the joiner done twice is the
reverse, and the joining is the bare joiner. -/
theorem where_a_genuine_joining_taken_twice_is_reversed_the_joiner_done_twice_is_the_reverse
    (J : Matrix (Fin 2) (Fin 2) GaussianInt)
    (h : J * !![0, -1; 1, 0] = -(!![0, -1; 1, 0] * J)) (hw : J.conjTranspose * J = 1)
    (c s k : ℤ) (hs : s ≠ 0) (hk : 0 < k)
    (hT : (c • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) + s • J) *
      (c • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) + s • J) =
        (-k) • (1 : Matrix (Fin 2) (Fin 2) GaussianInt)) :
    J * J = (-1 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) ∧ c = 0 := by
  obtain ⟨p, q, rfl⟩ := a_table_that_turns_the_knock_of_the_side_round_has_the_shape_p_q_q_minus_p J h
  rcases so_done_twice_it_is_doing_nothing_or_the_reverse p q hw with hJ | hJ
  · exfalso
    rw [a_joining_taken_twice _ 1 c s hJ] at hT
    obtain ⟨-, hx⟩ := it_is_no_whole_mix_of_doing_nothing p q hw _ _ _ hT
    nlinarith [sq_nonneg c, sq_nonneg s]
  · refine ⟨hJ, ?_⟩
    rw [a_joining_taken_twice _ (-1) c s hJ] at hT
    obtain ⟨hy, -⟩ := it_is_no_whole_mix_of_doing_nothing p q hw _ _ _ hT
    rcases mul_eq_zero.mp hy with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · norm_num at h3
      · exact h3
    · exact absurd h2 hs

/-- 8. Where a genuine joining taken four times is a negative multiple of doing nothing, the joiner done twice
is the reverse, and c is s or minus s. -/
theorem where_a_genuine_joining_taken_four_times_is_reversed_the_joiner_done_twice_is_the_reverse
    (J : Matrix (Fin 2) (Fin 2) GaussianInt)
    (h : J * !![0, -1; 1, 0] = -(!![0, -1; 1, 0] * J)) (hw : J.conjTranspose * J = 1)
    (c s k : ℤ) (hk : 0 < k)
    (hT : ((c • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) + s • J) *
      (c • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) + s • J)) *
      ((c • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) + s • J) *
      (c • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) + s • J)) =
        (-k) • (1 : Matrix (Fin 2) (Fin 2) GaussianInt)) :
    J * J = (-1 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) ∧ (c = s ∨ c = -s) := by
  obtain ⟨p, q, rfl⟩ := a_table_that_turns_the_knock_of_the_side_round_has_the_shape_p_q_q_minus_p J h
  rcases so_done_twice_it_is_doing_nothing_or_the_reverse p q hw with hJ | hJ
  · exfalso
    rw [a_joining_taken_twice _ 1 c s hJ, a_joining_taken_twice _ 1 _ _ hJ] at hT
    obtain ⟨-, hx⟩ := it_is_no_whole_mix_of_doing_nothing p q hw _ _ _ hT
    nlinarith [sq_nonneg (c * c + 1 * (s * s)), sq_nonneg (2 * c * s)]
  · refine ⟨hJ, ?_⟩
    rw [a_joining_taken_twice _ (-1) c s hJ, a_joining_taken_twice _ (-1) _ _ hJ] at hT
    obtain ⟨hy, hx⟩ := it_is_no_whole_mix_of_doing_nothing p q hw _ _ _ hT
    have hA : c * c + -1 * (s * s) = 0 := by
      rcases mul_eq_zero.mp hy with h2 | h2
      · rcases mul_eq_zero.mp h2 with h3 | h3
        · norm_num at h3
        · exact h3
      · exfalso
        rw [h2] at hx
        nlinarith [sq_nonneg (c * c + -1 * (s * s))]
    have hcs : (c - s) * (c + s) = 0 := by linarith
    rcases mul_eq_zero.mp hcs with h4 | h4
    · left; linarith
    · right; linarith

/-- 10. Where a mix with both numbers not nought, taken four times, is any whole multiple of doing nothing at all,
the joiner done twice is the reverse, c is s or minus s, and the multiple is negative. -/
theorem where_a_genuine_mix_taken_four_times_comes_back_at_all_the_joiner_done_twice_is_the_reverse
    (J : Matrix (Fin 2) (Fin 2) GaussianInt)
    (h : J * !![0, -1; 1, 0] = -(!![0, -1; 1, 0] * J)) (hw : J.conjTranspose * J = 1)
    (c s m : ℤ) (hc : c ≠ 0) (hs : s ≠ 0)
    (hT : ((c • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) + s • J) *
      (c • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) + s • J)) *
      ((c • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) + s • J) *
      (c • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) + s • J)) =
        m • (1 : Matrix (Fin 2) (Fin 2) GaussianInt)) :
    J * J = (-1 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) ∧ (c = s ∨ c = -s) ∧ m < 0 := by
  obtain ⟨p, q, rfl⟩ := a_table_that_turns_the_knock_of_the_side_round_has_the_shape_p_q_q_minus_p J h
  have hB : 2 * c * s ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp h0 with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · norm_num at h3
      · exact hc h3
    · exact hs h2
  rcases so_done_twice_it_is_doing_nothing_or_the_reverse p q hw with hJ | hJ
  · exfalso
    rw [a_joining_taken_twice _ 1 c s hJ, a_joining_taken_twice _ 1 _ _ hJ] at hT
    obtain ⟨hy, -⟩ := it_is_no_whole_mix_of_doing_nothing p q hw _ _ _ hT
    have hA : c * c + 1 * (s * s) ≠ 0 := by
      have : 0 < s * s := mul_self_pos.mpr hs
      nlinarith [mul_self_nonneg c]
    rcases mul_eq_zero.mp hy with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · norm_num at h3
      · exact hA h3
    · exact hB h2
  · refine ⟨hJ, ?_⟩
    rw [a_joining_taken_twice _ (-1) c s hJ, a_joining_taken_twice _ (-1) _ _ hJ] at hT
    obtain ⟨hy, hx⟩ := it_is_no_whole_mix_of_doing_nothing p q hw _ _ _ hT
    have hA : c * c + -1 * (s * s) = 0 := by
      rcases mul_eq_zero.mp hy with h2 | h2
      · rcases mul_eq_zero.mp h2 with h3 | h3
        · norm_num at h3
        · exact h3
      · exact absurd h2 hB
    have hcs : (c - s) * (c + s) = 0 := by linarith
    refine ⟨?_, ?_⟩
    · rcases mul_eq_zero.mp hcs with h4 | h4
      · left; linarith
      · right; linarith
    · rw [hA] at hx
      have : 0 < (2 * c * s) * (2 * c * s) := mul_self_pos.mpr hB
      linarith

/-- 9. Controls. The joiner (i, 0; 0, -i) is whole, keeps the weight, turns the knock of the side round, and done
twice is the reverse; with c and s one, the joining taken four times is minus four. The joiner (1, 0; 0, -1) is
whole, keeps the weight, turns the knock of the side round, and done twice is doing nothing. -/
theorem two_controls :
    (!![(⟨0, 1⟩ : GaussianInt), 0; 0, -⟨0, 1⟩] * !![0, -1; 1, 0] =
        -(!![0, -1; 1, 0] * !![(⟨0, 1⟩ : GaussianInt), 0; 0, -⟨0, 1⟩]) ∧
      (!![(⟨0, 1⟩ : GaussianInt), 0; 0, -⟨0, 1⟩]).conjTranspose *
        !![(⟨0, 1⟩ : GaussianInt), 0; 0, -⟨0, 1⟩] = 1 ∧
      !![(⟨0, 1⟩ : GaussianInt), 0; 0, -⟨0, 1⟩] * !![(⟨0, 1⟩ : GaussianInt), 0; 0, -⟨0, 1⟩] =
        (-1 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) ∧
      ((1 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) +
          (1 : ℤ) • !![(⟨0, 1⟩ : GaussianInt), 0; 0, -⟨0, 1⟩]) *
        ((1 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) +
          (1 : ℤ) • !![(⟨0, 1⟩ : GaussianInt), 0; 0, -⟨0, 1⟩]) *
        (((1 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) +
          (1 : ℤ) • !![(⟨0, 1⟩ : GaussianInt), 0; 0, -⟨0, 1⟩]) *
        ((1 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) +
          (1 : ℤ) • !![(⟨0, 1⟩ : GaussianInt), 0; 0, -⟨0, 1⟩])) =
        (-4 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) GaussianInt)) ∧
    (!![(1 : GaussianInt), 0; 0, -1] * !![0, -1; 1, 0] =
        -(!![0, -1; 1, 0] * !![(1 : GaussianInt), 0; 0, -1]) ∧
      (!![(1 : GaussianInt), 0; 0, -1]).conjTranspose * !![(1 : GaussianInt), 0; 0, -1] = 1 ∧
      !![(1 : GaussianInt), 0; 0, -1] * !![(1 : GaussianInt), 0; 0, -1] =
        (1 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) GaussianInt)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    funext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply] <;>
    rfl

end APFPaper6.WholeJoinerOnTwoArms
