/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-04; not gated, not reviewed)
name: APFPaper6_the_joining_numbers_are_counts_of_ways_and_with_them_a_mix_that_comes_back_in_four_makes_the_joiner_done_twice_the_reverse_up_to_size_with_no_wholeness_or_weight
title: The joining's numbers are counts of ways; with them, a mix of doing nothing and the joiner that comes back in four makes the joiner done twice the reverse up to size, over the complex numbers, with no wholeness and no weight; and a control shows the counts are what decide it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 4 December, 09:07 Pacific: "Ok, close the first two", of the
 three assumptions of pass 354 listed at 09:06: (1) the joiner is whole, (2) the joining is c times doing
 nothing plus s times the joiner with c and s whole. A direction; not a ruling. Rulings used, as recorded:
 19 November 09:43 HST, where ways meet what is counted is the ways one at a time and two at a time;
 20 November 13:10 HST, numbers multiply along a way and add where ways meet (derived by this seat that day);
 20 November 21:31 and 18:10 HST, the joining turn is a hold and a hold comes back; 19 November 05:17 HST, once
 fully round is the reverse where two ways meet. Pass 354 for the same result on whole tables of weight one.
status: Theorems over the complex numbers on two-by-two tables, and over any ring for the count. Readings, as
 hypotheses: a way's number read as two arms; at the meeting each way that meets contributes doing nothing (it
 goes straight) or the joiner (it is carried across), and nothing of its own; the joiner turns the knock of the
 side round and is not nought. Nothing is derived from the six inputs.
statement: in words.
 1. A table over the complex numbers that turns the knock of the side round has the shape (p, q; q, -p).
 2. Such a table done twice is p squared plus q squared times doing nothing.
 3. If it is not nought, it is no mix of doing nothing: x + y J = z only when y is nought and x is z.
 4. In any algebra over the complex numbers, (c + s J) twice is (c c + e s s) + 2 c s J where J J = e.
 5. Where ways meet, each going straight or carried across, the joining is the number of straight ways times
    doing nothing plus the number of carried ways times the joiner: its two numbers are counts.
 6. Over the complex numbers, with no wholeness and no weight: if a mix with plain numbers c and s, neither
    nought, taken four times is any multiple of doing nothing, then the joiner done twice is a negative plain
    multiple of doing nothing (the reverse up to size), c squared over s squared, and the multiple is
    minus four c to the fourth.
 7. The bare joiner (c nought): if s J taken twice is a negative plain multiple of doing nothing, the joiner done
    twice is a negative plain multiple of doing nothing.
 8. Control: (1, 0; 0, -1) turns the knock of the side round, is not nought, and done twice is doing nothing; so
    by 6 no mix through it with plain numbers comes back in four. But with the carried way allowed the number i,
    the mix one plus i times it, taken four times, is minus four: it comes back reversed. So it is the counts,
    plain numbers, that decide it.
what this closes, and what it does not:
 - Assumption 1 (the joiner whole) is not needed for "done twice is the reverse, up to size": statement 6 holds
   over the complex numbers. Wholeness and weight one (pass 354) fix the size to one; they are not what makes it
   the reverse.
 - Assumption 2 (the joining's numbers plain and whole) is the count: statement 5, from the rulings that numbers
   add where ways meet and that what is counted is the ways. Statement 8 shows it is load-bearing.
 - Not closed: that each way that meets contributes doing nothing or the joiner and nothing of its own (the
   reading in the status line); that a way's number is two arms (assumption 3, the carrier).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

set_option autoImplicit false

namespace APFPaper6.JoiningNumbersAreCounts

open Matrix

/-- 1. A table that turns the knock of the side round has the shape (p, q; q, -p). -/
theorem a_complex_table_that_turns_the_knock_of_the_side_round_has_the_shape_p_q_q_minus_p
    (J : Matrix (Fin 2) (Fin 2) ℂ)
    (h : J * !![0, -1; 1, 0] = -(!![0, -1; 1, 0] * J)) :
    ∃ p q : ℂ, J = !![p, q; q, -p] := by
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

/-- 2. Such a table done twice is p squared plus q squared times doing nothing. -/
theorem such_a_complex_table_done_twice_is_one_number_times_doing_nothing (p q : ℂ) :
    !![p, q; q, -p] * !![p, q; q, -p] = (p * p + q * q) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.mul_fin_two]
  funext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- 3. If it is not nought, it is no mix of doing nothing. -/
theorem if_not_nought_it_is_no_mix_of_doing_nothing (p q : ℂ)
    (hJ : (!![p, q; q, -p] : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0) (x y z : ℂ)
    (hxyz : x • (1 : Matrix (Fin 2) (Fin 2) ℂ) + y • !![p, q; q, -p] = z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    y = 0 ∧ x = z := by
  have e00 := congrFun (congrFun hxyz 0) 0
  have e01 := congrFun (congrFun hxyz 0) 1
  have e11 := congrFun (congrFun hxyz 1) 1
  simp only [Matrix.add_apply, Matrix.smul_apply] at e00 e01 e11
  simp at e00 e01 e11
  have hy : y = 0 := by
    by_contra hy
    have hq : q = 0 := e01.resolve_left hy
    have hp : p = 0 := by
      have h2 : (2 : ℂ) * (y * p) = 0 := by linear_combination e00 - e11
      rcases mul_eq_zero.mp h2 with h3 | h3
      · norm_num at h3
      · exact (mul_eq_zero.mp h3).resolve_left hy
    apply hJ
    rw [hp, hq]
    funext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨hy, ?_⟩
  rw [hy] at e00
  simpa using e00

/-- 4. In any algebra over the complex numbers, (c + s J) twice, where J J = e. -/
theorem a_mix_taken_twice {A : Type*} [Ring A] [Algebra ℂ A] (J : A) (e c s : ℂ)
    (hJ : J * J = e • (1 : A)) :
    (c • (1 : A) + s • J) * (c • (1 : A) + s • J) = (c * c + e * (s * s)) • (1 : A) + (2 * c * s) • J := by
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hJ, smul_smul]
  module

/-- 5. Where ways meet, each going straight or carried across, the joining is the number of straight ways times
doing nothing plus the number of carried ways times the joiner. -/
theorem where_ways_meet_the_joinings_two_numbers_are_counts {A : Type*} [Ring A] (J : A) :
    ∀ ways : List Bool,
      (ways.map (fun carried => if carried then J else 1)).sum =
        (ways.count false) • (1 : A) + (ways.count true) • J := by
  intro ways
  induction ways with
  | nil => simp
  | cons b ways ih =>
    cases b
    · simp only [List.map_cons, List.sum_cons, ih, List.count_cons_self, List.count_cons_of_ne
        (by decide : (false : Bool) ≠ true)]
      simp only [Bool.false_eq_true, ↓reduceIte, add_smul, one_smul]
      abel
    · simp only [List.map_cons, List.sum_cons, ih, List.count_cons_self, List.count_cons_of_ne
        (by decide : (true : Bool) ≠ false)]
      simp only [↓reduceIte, add_smul, one_smul]
      abel

/-- 6. Over the complex numbers, with no wholeness and no weight: a mix with plain numbers, neither nought, that
taken four times is any multiple of doing nothing makes the joiner done twice the reverse up to size. -/
theorem a_mix_with_counts_that_comes_back_in_four_makes_the_joiner_done_twice_the_reverse_up_to_size
    (J : Matrix (Fin 2) (Fin 2) ℂ)
    (h : J * !![0, -1; 1, 0] = -(!![0, -1; 1, 0] * J)) (hJ0 : J ≠ 0)
    (c s : ℝ) (hc : c ≠ 0) (hs : s ≠ 0) (m : ℂ)
    (hT : (((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (s : ℂ) • J) *
      ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (s : ℂ) • J)) *
      (((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (s : ℂ) • J) *
      ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (s : ℂ) • J)) = m • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    J * J = ((-(c ^ 2 / s ^ 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧ 0 < c ^ 2 / s ^ 2 ∧
      m = ((-(4 * c ^ 4) : ℝ) : ℂ) := by
  obtain ⟨p, q, rfl⟩ := a_complex_table_that_turns_the_knock_of_the_side_round_has_the_shape_p_q_q_minus_p J h
  have hsq := such_a_complex_table_done_twice_is_one_number_times_doing_nothing p q
  rw [a_mix_taken_twice _ (p * p + q * q) (c : ℂ) (s : ℂ) hsq, a_mix_taken_twice _ (p * p + q * q) _ _ hsq] at hT
  obtain ⟨hy, hx⟩ := if_not_nought_it_is_no_mix_of_doing_nothing p q hJ0 _ _ _ hT
  have hB : (2 * (c : ℂ) * (s : ℂ)) ≠ 0 := by
    have : (2 * c * s : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hA : (c : ℂ) * c + (p * p + q * q) * ((s : ℂ) * s) = 0 := by
    rcases mul_eq_zero.mp hy with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · norm_num at h3
      · exact h3
    · exact absurd h2 hB
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hlam : p * p + q * q = ((-(c ^ 2 / s ^ 2) : ℝ) : ℂ) := by
    push_cast
    field_simp
    linear_combination hA
  refine ⟨?_, by positivity, ?_⟩
  · rw [hsq, hlam]
  · rw [hA, hlam] at hx
    rw [← hx]
    push_cast
    field_simp
    ring

/-- 7. The bare joiner: if s J taken twice is a negative plain multiple of doing nothing, the joiner done twice is
a negative plain multiple of doing nothing. -/
theorem the_bare_joiner_reversed_in_two_is_the_reverse_up_to_size_done_twice
    (J : Matrix (Fin 2) (Fin 2) ℂ) (s k : ℝ) (hs : s ≠ 0) (hk : 0 < k)
    (hT : ((s : ℂ) • J) * ((s : ℂ) • J) = ((-k : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    J * J = ((-(k / s ^ 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧ 0 < k / s ^ 2 := by
  refine ⟨?_, by positivity⟩
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  rw [smul_mul_smul_comm] at hT
  have h2 : J * J = ((s : ℂ) * s)⁻¹ • (((-k : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [← hT, smul_smul, inv_mul_cancel₀ (mul_ne_zero hs' hs'), one_smul]
  rw [h2, smul_smul]
  congr 1
  push_cast
  field_simp

/-- 8. Control: the mirror-like joiner (1, 0; 0, -1) turns the knock of the side round, is not nought, and done
twice is doing nothing; but with the number i allowed on the carried way, one plus i times it, taken four times,
is minus four. -/
theorem a_control_the_counts_are_what_decide_it :
    (!![(1 : ℂ), 0; 0, -1] * !![0, -1; 1, 0] = -(!![0, -1; 1, 0] * !![(1 : ℂ), 0; 0, -1])) ∧
    (!![(1 : ℂ), 0; 0, -1] ≠ 0) ∧
    (!![(1 : ℂ), 0; 0, -1] * !![(1 : ℂ), 0; 0, -1] = (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (((1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.I • !![(1 : ℂ), 0; 0, -1]) *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.I • !![(1 : ℂ), 0; 0, -1]) *
      (((1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.I • !![(1 : ℂ), 0; 0, -1]) *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.I • !![(1 : ℂ), 0; 0, -1])) =
        (-4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro h0
    have := congrFun (congrFun h0 0) 0
    simp at this
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · funext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring_nf <;>
      simp [Complex.ext_iff] <;> norm_num

end APFPaper6.JoiningNumbersAreCounts
