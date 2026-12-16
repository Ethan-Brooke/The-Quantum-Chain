/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_a_joiner_that_exchanges_the_halves_and_keeps_the_weight_is_done_twice_the_reverse_whatever_numbers_it_carries_so_with_counts_there_is_no_third_turn
title: A joiner that exchanges the halves and keeps the weight is done twice the reverse, whatever numbers it
 carries; so with counts there is no third turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-16 13:25 Pacific: "Yes", to "Shall I check whether that ruling rules out a
 third-turn joining, so the result holds for every number a context can carry?" (the ruling of 20 November 00:55:
 at one place two things hold pairs, sums of pairs, and one quarter turn shared, and nothing more). Used: Sib 530's
 `APFSib.JoiningFineness` (a whole joining comes back only on the eight lines, and the joining taken n times); the
 typed fact that the joining numbers are counts of ways (pass 355); the ruling of 20 November 18:10 (a turn that
 never comes back is not a hold); the ruling of 16 November (a hold rearranges by a permutation, so loses nothing).
status: RESEARCH, record 196. Not of record.
statement: in words. On two arms a joiner exchanges the halves: it is the table (0, a; b, 0), with any complex
 numbers a and b. A joining is c times doing nothing plus s times the joiner.
 1. The joining is the table (c, s a; s b, c).
 2. If the joiner keeps the weight, and a joining with c and s not nought keeps the weight up to size, then the
    joiner done twice is the reverse: a b = -1. Nothing is asked of a and b but that.
 3. So with counts c and s above nought, such a joining comes back to a plain number after some steps only when
    c = s: the eighth turn. No third turn, and no turn finer than the eighth, whatever numbers the joiner carries.
 4. Control: the joiner with a = b = root three times i exchanges the halves but has weight three, so it does not
    keep the weight. Done twice it is minus three. The joining with counts one and one keeps the weight up to
    size four, and taken three times it is minus eight: it comes back in three, the third turn.
note: What it means. The ruling of 00:55 does not rule out a third-turn joining. It says how two things' numbers
 join (one quarter turn shared), not which numbers there are; on K4's carrier, which has real multiples, the
 cube roots of one are numbers. What rules the third turn out, at every number a context can carry, is 2 and 3: the joiner keeps
 the weight, the joining loses nothing up to size (as a hold does), and its numbers are counts. By 4, the joiner's
 keeping the weight is the condition that does the work: drop it and the counts one and one give the third turn.
 With 2, the joining c + s J is the whole two-part number (c, s), and Sib 530 applies with no appeal to which
 numbers the joiner carries. The same closes the reading of a joining turn of pi over 4N for N above one: its c
 over s is not a ratio of counts. WHAT IT DOES NOT SHOW. That a joiner must keep the weight: the 16 November ruling
 gives that a hold loses nothing; that the joiner itself is a hold is this seat's reading. Joiners on more than
 two arms. That the joining turn of the ruling of 21:31 is c + i s G on the relay walk (Sib 529's reading). No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_whole_joining_comes_back_only_on_the_eight_lines_at_every_size_so_no_finer_context_gives_a_finer_joining_angle_than_the_eighth_turn
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

open Matrix

namespace APFSib.ThirdTurn

theorem the_joining_as_a_table (c s : ℤ) (a b : ℂ) :
    (c : Matrix (Fin 2) (Fin 2) ℂ) + (s : Matrix (Fin 2) (Fin 2) ℂ) * !![0, a; b, 0] =
      !![(c : ℂ), s * a; s * b, c] := by
  rw [← diagonal_intCast, ← diagonal_intCast]
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagonal_apply, Matrix.mul_apply]

theorem a_joiner_that_keeps_the_weight_and_whose_joining_does_is_done_twice_the_reverse
    (a b : ℂ) (hJ : (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * !![0, a; b, 0] = 1)
    (c s : ℤ) (hc : c ≠ 0) (hs : s ≠ 0) (κ : ℂ)
    (hw : ((c : Matrix (Fin 2) (Fin 2) ℂ) + (s : Matrix (Fin 2) (Fin 2) ℂ) * !![0, a; b, 0])ᴴ *
      ((c : Matrix (Fin 2) (Fin 2) ℂ) + (s : Matrix (Fin 2) (Fin 2) ℂ) * !![0, a; b, 0]) = κ • 1) :
    (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, a; b, 0] = -1 := by
  rw [the_joining_as_a_table] at hw
  have h01 := congrFun (congrFun hw 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at h01
  have h11 := congrFun (congrFun hJ 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at h11
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hab : a + (starRingEnd ℂ) b = 0 := by
    have : (c : ℂ) * (s : ℂ) * (a + (starRingEnd ℂ) b) = 0 := by linear_combination h01
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 (mul_ne_zero hc' hs')
    · exact h1
  have hb : b = -(starRingEnd ℂ) a := by
    have := congrArg (starRingEnd ℂ) hab
    simp at this
    linear_combination this
  have hprod : a * b = -1 := by rw [hb]; linear_combination (-1 : ℂ) * h11
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hprod, mul_comm b a]

theorem with_counts_the_joining_comes_back_only_as_the_eighth_turn
    (a b : ℂ) (hJ : (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * !![0, a; b, 0] = 1)
    (c s : ℤ) (hc : 0 < c) (hs : 0 < s) (κ : ℂ)
    (hw : ((c : Matrix (Fin 2) (Fin 2) ℂ) + (s : Matrix (Fin 2) (Fin 2) ℂ) * !![0, a; b, 0])ᴴ *
      ((c : Matrix (Fin 2) (Fin 2) ℂ) + (s : Matrix (Fin 2) (Fin 2) ℂ) * !![0, a; b, 0]) = κ • 1)
    (hback : ∃ n : ℕ, 0 < n ∧ ∃ l : ℂ,
      ((c : Matrix (Fin 2) (Fin 2) ℂ) + (s : Matrix (Fin 2) (Fin 2) ℂ) * !![0, a; b, 0]) ^ n = l • 1) :
    c = s := by
  have hJJ := a_joiner_that_keeps_the_weight_and_whose_joining_does_is_done_twice_the_reverse a b hJ c s
    hc.ne' hs.ne' κ hw
  obtain ⟨n, hn, l, hl⟩ := hback
  rw [APFSib.JoiningFineness.the_joining_taken_n_times _ hJJ c s n] at hl
  have h01 := congrFun (congrFun hl 0) 1
  rw [← diagonal_intCast, ← diagonal_intCast] at h01
  simp [diagonal_apply, Matrix.mul_apply] at h01
  have h11 := congrFun (congrFun hJ 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at h11
  have ha : a ≠ 0 := by
    intro h0; rw [h0] at h11; simp at h11
  have him' : ((⟨c, s⟩ : GaussianInt) ^ n).im = 0 := by
    rcases h01 with h | h
    · exact h
    · exact absurd h ha
  rcases (APFSib.JoiningFineness.a_whole_joining_comes_back_only_on_the_eight_lines c s).1 ⟨n, hn, him'⟩ with
    h | h | h | h <;> omega

theorem a_joiner_of_size_root_three_lets_one_and_one_come_back_in_three :
    let r : ℂ := ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I
    (!![0, r; r, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, r; r, 0] = (-3 : ℂ) • 1 ∧
    (!![0, r; r, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * !![0, r; r, 0] = (3 : ℂ) • 1 ∧
    (!![1, r; r, 1] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * !![1, r; r, 1] = (4 : ℂ) • 1 ∧
    (!![1, r; r, 1] : Matrix (Fin 2) (Fin 2) ℂ) ^ 3 = (-8 : ℂ) • 1 := by
  intro r
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hr : r * r = -3 := by
    simp only [r]; linear_combination (Complex.I * Complex.I) * h3 + 3 * Complex.I_mul_I
  have hrc : (starRingEnd ℂ) r = -r := by
    simp only [r, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  clear_value r
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hr]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hrc, hr]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hrc, hr] <;> ring_nf
  · rw [pow_succ, pow_succ, pow_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination 3 * hr | linear_combination r * hr

end APFSib.ThirdTurn
