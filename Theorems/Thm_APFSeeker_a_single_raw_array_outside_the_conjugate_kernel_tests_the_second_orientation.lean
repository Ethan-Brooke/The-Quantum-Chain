/-
APF Foundation Ledger — private research, Seeker 231
name: APFSeeker_a_single_raw_array_outside_the_conjugate_kernel_tests_the_second_orientation
title: A single raw array detects the second orientation exactly when its conjugate component is nonzero
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 565, JointSheets, Seeker 132, 222 and 230A.
statement: A single raw array detects the second orientation exactly when its conjugate component is nonzero.
note: Private research. Supplied receiver where applicable. No general selection of the physical reading or count change.
-/
import Theorems.Thm_APFSeeker_on_the_unprojected_joint_the_simultaneous_reverse_is_equivalent_to_forgetting_which_member_turned

set_option autoImplicit false

namespace Seeker.Test231

open APFSib.JointSheets

/-- What fails to reverse is determined by one integer diagonal, even for non-pairs. -/
theorem defect (R : JointM →+ GaussianInt)
    (first : ∀ C, R (knockFirst C) = ⟨0,1⟩ * R C) (C : JointM) :
    R (knockFirst (knockSecond C)) + R C =
      conjReading C * R !![1,0;0,1] := by
  let E : JointM := !![1,0;0,1]
  have split : knockFirst (knockSecond C) + C =
      (conjReading C).re • E + (conjReading C).im • knockFirst E := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E,conjReading,knockFirst,knockSecond] <;> ring
  have parts (z : GaussianInt) :
      (z.re : GaussianInt) + (z.im : GaussianInt) * ⟨0,1⟩ = z := by
    ext <;> simp
  rw [← map_add,split,map_add,map_zsmul,map_zsmul,first,
    zsmul_eq_mul,zsmul_eq_mul,← mul_assoc,← add_mul,parts]

theorem localIff (R : JointM →+ GaussianInt)
    (first : ∀ C, R (knockFirst C) = ⟨0,1⟩ * R C) (C : JointM) :
    R (knockFirst (knockSecond C)) = -R C ↔
      conjReading C = 0 ∨ ∀ D, R (knockSecond D) = ⟨0,1⟩ * R D := by
  have unit : conjReading (pairM 1 1) = 1 := by decide
  rw [Sign230.singlePair R first, ← add_eq_zero_iff_eq_neg, ← add_eq_zero_iff_eq_neg,
    defect R first, defect R first,unit,one_mul,mul_eq_zero]

end Seeker.Test231
