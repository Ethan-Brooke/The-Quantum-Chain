/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_the_joiner_is_a_corner_a_whole_corner_done_four_times_nothing_turns_each_half_by_a_quarter_turn_so_it_keeps_the_weight_and_the_joining_comes_back_only_as_the_eighth_turn
title: The joiner is a corner: a whole corner done four times nothing turns each half by a quarter turn, so it
 keeps the weight, and the joining comes back only as the eighth turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-16 13:35 Pacific: "Derive the answer", to "Is the joiner a hold, so that it
 keeps the weight?" (Sib 531, which took the joiner's keeping the weight as this seat's reading). Used: Sib 531's
 `APFSib.ThirdTurn` and Sib 530's `APFSib.JoiningFineness`; the rulings of 19 November 07:30 (a corner is a quarter
 turn of what it holds), 21 November (at a corner the quarter turn is about the third axis) and 20 November 21:31
 (the turn that joins the two hands is a hold; the grid's own: the quarter turn of the headings or the half turn);
 the builder's joining of 19 November, a turn about the third axis, c times each and s times the other; the typed
 fact that the joining numbers are counts, the carried way being taken by the joiner (pass 355); the whole
 two-part numbers of the tree (row 1645).
status: RESEARCH, record 196. Not of record.
statement: in words. A corner exchanges the halves: the table (0, u; v, 0), with u and v whole two-part numbers.
 1. A quarter turn (a unit of the whole two-part numbers) has weight one.
 2. If a whole corner done four times is doing nothing, then u and v are quarter turns.
 3. A corner whose two entries are quarter turns keeps the weight.
 4. So a whole corner done four times nothing, under a joining with c and s not nought that keeps the weight up to
    size, done twice is the reverse.
 5. And through it a joining by counts c and s above nought comes back to a plain number only when c = s: the
    eighth turn.
 6. The relay walk's joiner i G, with i on both halves, done four times is doing nothing.
note: The derivation, in words. The joiner is what carries a way across where ways meet (pass 355): the turn about
 the third axis of the 19 November joining, which by the ruling of 21 November is the quarter turn at a corner. By
 the ruling of 19 November 07:30 a corner is a quarter turn of what it holds; read as a whole table that done four
 times is doing nothing, 2 gives that it turns each half by a quarter turn, and 1 and 3 that it keeps the weight.
 The hold rulings alone (16 November: a hold rearranges by a permutation; 21:31: the joining turn is a hold) give
 only "up to size", which Sib 531's control shows is not enough: a joiner of weight three lets counts one and one
 come back in three. With the corner ruling, 4 and 5 hold, and Sib 531's reading is no longer needed. So the
 joiner keeps the weight, the joining's angle is the eighth or the quarter turn at every fineness and for every
 number, and on the relay walk with holds at every place the one mass is a twelfth of a turn a round. WHAT IT DOES
 NOT SHOW. That the joiner is the corner of the 07:30 ruling: that is read from the rulings named, not typed; nor
 that "a quarter turn of what it holds" is done-four-times-nothing on the table, the reading of 2. Joiners on more
 than two arms. That c + i s G is the joining on the relay walk (Sib 529's reading). No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_joiner_that_exchanges_the_halves_and_keeps_the_weight_is_done_twice_the_reverse_whatever_numbers_it_carries_so_with_counts_there_is_no_third_turn

set_option autoImplicit false

open Matrix

namespace APFSib.TheCorner

/-- **1. A quarter turn has weight one.** A unit of the whole two-part numbers times its mirror is one. -/
theorem a_quarter_turn_has_weight_one (u : GaussianInt) (hu : IsUnit u) :
    (starRingEnd ℂ) (u : ℂ) * (u : ℂ) = 1 := by
  have hn : u.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) u).2 hu
  have h := GaussianInt.intCast_complex_norm u
  rw [hn, Int.cast_one] at h
  rw [← Complex.normSq_eq_conj_mul_self, ← h]

/-- **2. A whole corner done four times nothing turns each half by a quarter turn.** A whole table that
exchanges the halves, done four times doing nothing, has both its entries units. -/
theorem a_whole_corner_done_four_times_nothing_turns_each_half_by_a_quarter_turn (u v : GaussianInt)
    (h4 : (!![0, (u : ℂ); (v : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ) ^ 4 = 1) : IsUnit u ∧ IsUnit v := by
  have h00 := congrFun (congrFun h4 0) 0
  simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have huv : (u * v) * (u * v) = 1 := by
    apply GaussianInt.toComplex_injective
    simp only [GaussianInt.toComplex_mul, GaussianInt.toComplex_one]
    linear_combination h00
  have hunit : IsUnit (u * v) := IsUnit.of_mul_eq_one (u * v) huv
  exact ⟨isUnit_of_mul_isUnit_left hunit, isUnit_of_mul_isUnit_right hunit⟩

/-- **3. A corner of quarter turns keeps the weight.** -/
theorem a_corner_of_quarter_turns_keeps_the_weight (u v : GaussianInt) (hu : IsUnit u) (hv : IsUnit v) :
    (!![0, (u : ℂ); (v : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * !![0, (u : ℂ); (v : ℂ), 0] = 1 := by
  have h1 := a_quarter_turn_has_weight_one u hu
  have h2 := a_quarter_turn_has_weight_one v hv
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, h1, h2]

/-- **4. The corner done twice is the reverse.** A whole corner that exchanges the halves and done four times is
doing nothing, under a joining with `c` and `s` not nought that keeps the weight up to size. -/
theorem the_corner_done_twice_is_the_reverse (u v : GaussianInt)
    (h4 : (!![0, (u : ℂ); (v : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ) ^ 4 = 1)
    (c s : ℤ) (hc : c ≠ 0) (hs : s ≠ 0) (κ : ℂ)
    (hw : ((c : Matrix (Fin 2) (Fin 2) ℂ) + (s : Matrix (Fin 2) (Fin 2) ℂ) * !![0, (u : ℂ); (v : ℂ), 0])ᴴ *
      ((c : Matrix (Fin 2) (Fin 2) ℂ) + (s : Matrix (Fin 2) (Fin 2) ℂ) * !![0, (u : ℂ); (v : ℂ), 0]) = κ • 1) :
    (!![0, (u : ℂ); (v : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, (u : ℂ); (v : ℂ), 0] = -1 := by
  obtain ⟨hu, hv⟩ := a_whole_corner_done_four_times_nothing_turns_each_half_by_a_quarter_turn u v h4
  exact APFSib.ThirdTurn.a_joiner_that_keeps_the_weight_and_whose_joining_does_is_done_twice_the_reverse _ _
    (a_corner_of_quarter_turns_keeps_the_weight u v hu hv) c s hc hs κ hw

/-- **5. Through such a corner, a joining by counts comes back only as the eighth turn.** -/
theorem through_a_whole_corner_the_joining_comes_back_only_as_the_eighth_turn (u v : GaussianInt)
    (h4 : (!![0, (u : ℂ); (v : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ) ^ 4 = 1)
    (c s : ℤ) (hc : 0 < c) (hs : 0 < s) (κ : ℂ)
    (hw : ((c : Matrix (Fin 2) (Fin 2) ℂ) + (s : Matrix (Fin 2) (Fin 2) ℂ) * !![0, (u : ℂ); (v : ℂ), 0])ᴴ *
      ((c : Matrix (Fin 2) (Fin 2) ℂ) + (s : Matrix (Fin 2) (Fin 2) ℂ) * !![0, (u : ℂ); (v : ℂ), 0]) = κ • 1)
    (hback : ∃ n : ℕ, 0 < n ∧ ∃ l : ℂ,
      ((c : Matrix (Fin 2) (Fin 2) ℂ) + (s : Matrix (Fin 2) (Fin 2) ℂ) * !![0, (u : ℂ); (v : ℂ), 0]) ^ n = l • 1) :
    c = s := by
  obtain ⟨hu, hv⟩ := a_whole_corner_done_four_times_nothing_turns_each_half_by_a_quarter_turn u v h4
  exact APFSib.ThirdTurn.with_counts_the_joining_comes_back_only_as_the_eighth_turn _ _
    (a_corner_of_quarter_turns_keeps_the_weight u v hu hv) c s hc hs κ hw hback

/-- **6. The corner of the relay walk is such a corner.** The joiner `i G`, with `i` on both halves, done four
times is doing nothing. -/
theorem the_walks_corner_done_four_times_is_nothing :
    (!![0, ((⟨0, 1⟩ : GaussianInt) : ℂ); ((⟨0, 1⟩ : GaussianInt) : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ) ^ 4 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, GaussianInt.toComplex_def]

end APFSib.TheCorner
