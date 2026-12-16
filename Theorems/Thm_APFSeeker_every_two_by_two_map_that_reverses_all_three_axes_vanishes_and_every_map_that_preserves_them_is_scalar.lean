/-
APF Foundation Ledger — private research, Seeker 206
name: APFSeeker_every_two_by_two_map_that_reverses_all_three_axes_vanishes_and_every_map_that_preserves_them_is_scalar
title: The three actual Weyl axes leave only scalar maps in their common commutant
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, Sib's E4 half turn and Builder pass 760 on the two hands.
statement: The three actual Weyl axes leave only scalar maps in their common commutant. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoHandColumnOfTheOriginalSignsAndEvenSquaresOfTheGenerator

set_option autoImplicit false

namespace Seeker.Mass206

open APFOne.DiracWalk Matrix
open scoped ComplexConjugate

theorem preserve (P : M2) (x : P * gX = gX * P) (z : P * gZ = gZ * P) :
    P = P 0 0 • (1 : M2) := by
  have a := congrArg (fun M : M2 => M 0 1) x
  have b := congrArg (fun M : M2 => M 1 0) x
  have c := congrArg (fun M : M2 => M 0 1) z
  simp [Matrix.mul_apply,Fin.sum_univ_two,gX,gZ] at a b c
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination -a / 2
  · linear_combination b / 2
  · exact c.symm

theorem reverse (P : M2) (x : P * gX = -(gX * P)) (y : P * gY = -(gY * P))
    (z : P * gZ = -(gZ * P)) : P = 0 := by
  have a := congrArg (fun M : M2 => M 0 0) x
  have b := congrArg (fun M : M2 => M 1 1) x
  have c := congrArg (fun M : M2 => M 0 0) z
  have d := congrArg (fun M : M2 => M 0 0) y
  simp only [Matrix.neg_apply,Matrix.mul_apply,Fin.sum_univ_two] at a b c d
  simp [gX,gY,gZ] at a b c d
  have e : P 0 1 = P 1 0 := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    linear_combination d
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination a / 2
  · linear_combination c / 2 + e / 2
  · linear_combination c / 2 - e / 2
  · linear_combination -b / 2

end Seeker.Mass206
