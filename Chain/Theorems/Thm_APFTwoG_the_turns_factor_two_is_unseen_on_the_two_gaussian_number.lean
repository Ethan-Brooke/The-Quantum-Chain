/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFTwoG_the_turns_factor_two_is_unseen_on_the_two_gaussian_number
title: The turn's factor two is the weight of one plus i times the number, which is one object with it: so clause 32's
 positive scale is unseen, restated on two whole Gaussian numbers per heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 17:25 Pacific: "proceed", to Sib's question "Shall I restate the K4 and K5 ends
 on two Gaussian numbers per heading now, and answer Auditor 194A?" (the builder's tee-up of 17:17, advice (1)).
 RESTATED from
 Thm_APFSib_the_turns_factor_two_is_the_weight_of_one_plus_i_times_the_number_which_is_one_object_with_it_so_clause_32s_positive_scale_is_unseen
 by the table of Def_APFTwoG_AWaysNumberAsTwoWholeGaussianNumbersOneForEachHeadingTheirSumAndWholeMultiples: Num4 ->
 NumG, nadd -> gadd, nscale -> gscale, and the namespaces that touch the number moved under APFTwoG. Changed beyond
 the table: cpart is the restated one. checks/RESTATEMENT_DIFF.txt shows every line.
status: PROVED (standard axioms).
statement: in words. A way's weight is the trace of its rank-one matrix, the sum of its parts' squares. 1. The weight
 is the sum of the squares of the number's four whole parts. 2. The turned number weighs twice the number. 3. The
 number times one plus i weighs twice the number. 4. So the turned number weighs what one plus i times the number
 weighs. 5. A state and the state with its number times one plus i are one B01 object (row 1661). 6. So the turn's
 factor two in the trace is the weight between a number and a number that is one object with it: no record of the
 world sees it.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFTwoG_the_K5_reading_numbers_with_one_rank_one_matrix_are_one_B01_object_on_the_two_gaussian_number

set_option autoImplicit false

namespace APFTwoG.TheTurnsScale

open APFSib.Place APFTwoG.KFiveReading APFPaper1.Continuation APFPaper6.TurnRule3 APFTwoG.MarkWorld Matrix Complex

/-- 1. The weight is the sum of the squares of the four whole parts. -/
theorem the_weight_is_the_sum_of_the_parts_squares (q : NumG) :
    trace (vecMulVec (APFTwoG.Place.cpart q) (star (APFTwoG.Place.cpart q))) = ((q.r ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2 : ℤ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, Fin.sum_univ_two, APFTwoG.Place.cpart]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, sq] <;> ring

/-- 2. The turned number weighs twice the number. -/
theorem the_turned_number_weighs_twice (q : NumG) :
    trace (vecMulVec (APFTwoG.Place.cpart (relay q)) (star (APFTwoG.Place.cpart (relay q)))) =
      2 * trace (vecMulVec (APFTwoG.Place.cpart q) (star (APFTwoG.Place.cpart q))) := by
  rw [the_weight_is_the_sum_of_the_parts_squares, the_weight_is_the_sum_of_the_parts_squares]
  simp only [relay]
  push_cast
  ring

/-- 3. The number times one plus i weighs twice the number. -/
theorem one_plus_i_times_the_number_weighs_twice (q : NumG) :
    trace (vecMulVec (APFTwoG.Place.cpart (gmul 1 1 q)) (star (APFTwoG.Place.cpart (gmul 1 1 q)))) =
      2 * trace (vecMulVec (APFTwoG.Place.cpart q) (star (APFTwoG.Place.cpart q))) := by
  rw [the_weight_is_the_sum_of_the_parts_squares, the_weight_is_the_sum_of_the_parts_squares]
  simp only [gmul]
  push_cast
  ring

/-- 4. The turned number weighs what one plus i times the number weighs. -/
theorem the_turned_number_weighs_what_one_plus_i_times_it_weighs (q : NumG) :
    trace (vecMulVec (APFTwoG.Place.cpart (relay q)) (star (APFTwoG.Place.cpart (relay q)))) =
      trace (vecMulVec (APFTwoG.Place.cpart (gmul 1 1 q)) (star (APFTwoG.Place.cpart (gmul 1 1 q)))) := by
  rw [the_turned_number_weighs_twice, one_plus_i_times_the_number_weighs_twice]

/-- 5. A state and the state with its number times one plus i are one B01 object. -/
theorem one_plus_i_times_the_number_is_one_object_with_it (g : Fin 3) (x : St) :
    APFB01.physicalClass (InClass g) (gmulSt 1 1 x) = APFB01.physicalClass (InClass g) x :=
  a_state_and_its_number_times_a_nonzero_gaussian_integer_are_one_object 1 1 (Or.inl one_ne_zero) g x

/-- 6. So the turn's factor two is the weight between a number and a number that is one object with it. -/
theorem the_turns_factor_two_is_unseen (g : Fin 3) (x : St) :
    trace (vecMulVec (APFTwoG.Place.cpart (relay x.2)) (star (APFTwoG.Place.cpart (relay x.2)))) =
      trace (vecMulVec (APFTwoG.Place.cpart (gmulSt 1 1 x).2) (star (APFTwoG.Place.cpart (gmulSt 1 1 x).2))) ∧
    APFB01.physicalClass (InClass g) (gmulSt 1 1 x) = APFB01.physicalClass (InClass g) x :=
  ⟨the_turned_number_weighs_what_one_plus_i_times_it_weighs x.2, one_plus_i_times_the_number_is_one_object_with_it g x⟩

end APFTwoG.TheTurnsScale
