/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_both_member_knocks_preserve_a_lost_array_exactly_as_needed_to_split_its_two_parts
title: The two component arrays are integral and joint loss implies loss of each component
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: The two component arrays are integral and joint loss implies loss of each component. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheTwoIntegerPartsOfARawJointAndStabilityOfIndistinguishability

set_option autoImplicit false

namespace Seeker.Loss318

open APFSib.JointSheets Matrix

variable {V : Type*} [AddCommGroup V] {R : JointM →+ V}

theorem partValue (d : Bool) (X : JointM) :
    part d X = plane d (number d X).re (number d X).im := by
  cases d <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [part,number,plane,knockFirst,knockSecond,productReading,conjReading] <;> ring

theorem difference (d : Bool) (X Y : JointM) :
    number d (X-Y) = number d X - number d Y := by
  cases d <;> ext <;> simp [number,productReading,conjReading] <;> ring

theorem split (st : stable R) (X : JointM) (h : R X = 0) (d : Bool) :
    R (part d X) = 0 := by
  have q := (st _ (st X h).2).1
  cases d <;> simp [part,map_add,map_sub,h,q]

theorem recover [IsAddTorsionFree V] (X : JointM) (f : R (part false X) = 0)
    (g : R (part true X) = 0) : R X = 0 := by
  have two : part false X + part true X = (2 : ℤ) • X := by
    simp [part,two_smul]
  have e := congrArg R two
  rw [map_add,f,g,add_zero,map_zsmul] at e
  exact zsmul_right_injective (by decide : (2:ℤ) ≠ 0) (e.symm.trans (smul_zero _).symm)

end Seeker.Loss318
