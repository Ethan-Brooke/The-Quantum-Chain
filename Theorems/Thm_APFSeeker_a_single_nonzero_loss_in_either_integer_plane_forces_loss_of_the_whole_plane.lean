/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_a_single_nonzero_loss_in_either_integer_plane_forces_loss_of_the_whole_plane
title: In a torsion free additive target the first knock propagates one lost direction across its whole integer plane
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: In a torsion free additive target the first knock propagates one lost direction across its whole integer plane. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheTwoIntegerPartsOfARawJointAndStabilityOfIndistinguishability

set_option autoImplicit false

namespace Seeker.Loss318

open APFSib.JointSheets Matrix

variable {V : Type*} [AddCommGroup V] {R : JointM →+ V}

theorem turn (d : Bool) (a b : ℤ) :
    knockFirst (plane d a b) = plane d (-b) a := by
  cases d <;> simp [knockFirst,plane]

theorem span (d : Bool) (a b : ℤ) :
    a • plane d 1 0 + b • knockFirst (plane d 1 0) = plane d a b := by
  rw [turn]
  cases d <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [plane]

theorem pivot (d : Bool) (a b : ℤ) :
    a • plane d a b - b • knockFirst (plane d a b) =
      (a^2 + b^2) • plane d 1 0 := by
  rw [turn]
  cases d <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [plane] <;> ring

theorem oneLost [IsAddTorsionFree V] (st : stable R) (d : Bool) (a b : ℤ)
    (live : a ≠ 0 ∨ b ≠ 0) (lost : R (plane d a b) = 0) :
    R (plane d 1 0) = 0 := by
  have n : a^2 + b^2 ≠ 0 := by
    rcases live with h|h <;> nlinarith [sq_nonneg a,sq_nonneg b,sq_pos_of_ne_zero h]
  have e := congrArg R (pivot d a b)
  rw [map_sub,map_zsmul,map_zsmul,map_zsmul,lost,(st _ lost).1,
    smul_zero,smul_zero,sub_zero] at e
  exact zsmul_right_injective n (e.symm.trans (smul_zero _).symm)

theorem entire (st : stable R) (d : Bool) (h : R (plane d 1 0) = 0) (a b : ℤ) :
    R (plane d a b) = 0 := by
  rw [← span,map_add,map_zsmul,map_zsmul,h,(st _ h).1,smul_zero,smul_zero,add_zero]

end Seeker.Loss318
