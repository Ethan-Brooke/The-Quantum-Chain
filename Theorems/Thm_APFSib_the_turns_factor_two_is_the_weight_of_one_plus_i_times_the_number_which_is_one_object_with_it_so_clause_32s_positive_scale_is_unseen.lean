/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_the_turns_factor_two_is_the_weight_of_one_plus_i_times_the_number_which_is_one_object_with_it_so_clause_32s_positive_scale_is_unseen
title: The turn's factor two is the weight of one plus i times the number, which is one object with it: so clause
 32's positive scale is unseen
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 16:49 Pacific: "yes", to "start on a K5 end the same way". Row 1589's note: "The
 turn's factor two is the positive scale of call 37, named, not removed." Built on row 1661 (Sib's K5 reading check:
 a state and its number times a nonzero Gaussian integer are one B01 object) and row 1589 (the turn's matrix).
status: PROVED (standard axioms).
statement: in words. A way's weight is the trace of its rank-one matrix, the sum of its parts' squares.
 1. The weight is the sum of the squares of the number's four whole parts.
 2. The turned number weighs twice the number.
 3. The number times one plus i weighs twice the number.
 4. So the turned number weighs what one plus i times the number weighs.
 5. A state and the state with its number times one plus i are one B01 object (row 1661).
 6. So the turn's factor two in the trace is the weight between a number and a number that is one object with it:
    no record of the world sees it.
note: What it shows for call 37. Clause 32 asks that a move keep the trace; the K5 target (row 1588) asks it up to
 a positive scale, and row 1589 found the turn's scale two. The scale is the weight a Gaussian multiple carries, and
 by B01 that multiple is the number's own object. So the scale is unseen by every record: on the world's objects the
 turn keeps the trace. Research row: not an installed count change (record 196). No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged. Nothing here says a trace, a weight or a share is a probability.
-/
import Theorems.Thm_APFSib_the_K5_reading_checked_a_ways_records_forget_every_nonzero_gaussian_multiple_so_numbers_with_one_rank_one_matrix_are_one_B01_object

set_option autoImplicit false

namespace APFSib.TheTurnsScale

open APFSib.Place APFSib.KFiveReading APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.MarkWorld Matrix Complex

/-- 1. The weight is the sum of the squares of the four whole parts. -/
theorem the_weight_is_the_sum_of_the_parts_squares (q : Num4) :
    trace (vecMulVec (cpart q) (star (cpart q))) = ((q.r ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2 : ℤ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, Fin.sum_univ_two, cpart]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, sq] <;> ring

/-- 2. The turned number weighs twice the number. -/
theorem the_turned_number_weighs_twice (q : Num4) :
    trace (vecMulVec (cpart (relay q)) (star (cpart (relay q)))) =
      2 * trace (vecMulVec (cpart q) (star (cpart q))) := by
  rw [the_weight_is_the_sum_of_the_parts_squares, the_weight_is_the_sum_of_the_parts_squares]
  simp only [relay]
  push_cast
  ring

/-- 3. The number times one plus i weighs twice the number. -/
theorem one_plus_i_times_the_number_weighs_twice (q : Num4) :
    trace (vecMulVec (cpart (gmul 1 1 q)) (star (cpart (gmul 1 1 q)))) =
      2 * trace (vecMulVec (cpart q) (star (cpart q))) := by
  rw [the_weight_is_the_sum_of_the_parts_squares, the_weight_is_the_sum_of_the_parts_squares]
  simp only [gmul]
  push_cast
  ring

/-- 4. The turned number weighs what one plus i times the number weighs. -/
theorem the_turned_number_weighs_what_one_plus_i_times_it_weighs (q : Num4) :
    trace (vecMulVec (cpart (relay q)) (star (cpart (relay q)))) =
      trace (vecMulVec (cpart (gmul 1 1 q)) (star (cpart (gmul 1 1 q)))) := by
  rw [the_turned_number_weighs_twice, one_plus_i_times_the_number_weighs_twice]

/-- 5. A state and the state with its number times one plus i are one B01 object. -/
theorem one_plus_i_times_the_number_is_one_object_with_it (g : Fin 3) (x : St) :
    APFB01.physicalClass (InClass g) (gmulSt 1 1 x) = APFB01.physicalClass (InClass g) x :=
  a_state_and_its_number_times_a_nonzero_gaussian_integer_are_one_object 1 1 (Or.inl one_ne_zero) g x

/-- 6. So the turn's factor two is the weight between a number and a number that is one object with it. -/
theorem the_turns_factor_two_is_unseen (g : Fin 3) (x : St) :
    trace (vecMulVec (cpart (relay x.2)) (star (cpart (relay x.2)))) =
      trace (vecMulVec (cpart (gmulSt 1 1 x).2) (star (cpart (gmulSt 1 1 x).2))) ∧
    APFB01.physicalClass (InClass g) (gmulSt 1 1 x) = APFB01.physicalClass (InClass g) x :=
  ⟨the_turned_number_weighs_what_one_plus_i_times_it_weighs x.2, one_plus_i_times_the_number_is_one_object_with_it g x⟩

end APFSib.TheTurnsScale
