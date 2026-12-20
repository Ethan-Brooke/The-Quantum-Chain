/-
APF Foundation Ledger — private research, Seeker 230A
name: APFSeeker_on_the_unprojected_joint_the_simultaneous_reverse_is_equivalent_to_forgetting_which_member_turned
title: On the raw joint a simultaneous reversal tests sharing, and one unit pair suffices after the first orientation law
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements. Sib 565, JointSheets at 73ad8d6, Seeker 227 diagonal.
statement: The shared turn is equivalent to simultaneous reversal for an odd reading. For an additive Gaussian reading with the first orientation fixed, it suffices to test the unit pair before projection.
note: No lane. The test and its original physical realization are not assumed to follow from B06 or from pairOf.
-/
import Definitions.Def_APFSib_TheJointOfTwoOccupantsAsRecord152CountsItPairByPairEachMembersKnockTheProductReadingAndTheScore

set_option autoImplicit false

namespace Seeker.Sign230

open APFSib.JointSheets

theorem diagonalIff {A : Type*} [AddCommGroup A] (R : JointM → A)
    (odd : ∀ C, R (-C) = -R C) :
    (∀ C, R (knockFirst (knockSecond C)) = -R C) ↔
      ∀ C, R (knockFirst C) = R (knockSecond C) := by
  have twice (C : JointM) : knockSecond (knockSecond C) = -C := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [knockSecond]
  constructor
  · intro d C
    have e := d (knockSecond C)
    have neg : knockFirst (-C) = -knockFirst C := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [knockFirst]
    rw [twice,neg,odd] at e
    exact neg_injective e
  · intro h C
    rw [h,twice,odd]

/-- The difference of the two knocks uses only two integer directions. -/
theorem twoTests {A : Type*} [AddCommGroup A] (R : JointM →+ A) :
    (∀ C, R (knockFirst C) = R (knockSecond C)) ↔
      R !![0,0;1,0] = R !![0,1;0,0] ∧ R !![0,0;0,1] = -R !![1,0;0,0] := by
  constructor
  · intro h
    have a := h !![1,0;0,0]
    have b := (diagonalIff R (map_neg R)).mpr h !![1,0;0,0]
    exact ⟨a,b⟩
  rintro ⟨a,b⟩ C
  have sub : knockFirst C - knockSecond C =
      (C 0 1 - C 1 0) • (!![1,0;0,1] : JointM) +
      (C 0 0 + C 1 1) • (!![0,-1;1,0] : JointM) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [knockFirst,knockSecond] <;> ring
  have d : (!![1,0;0,1] : JointM) = !![1,0;0,0] + !![0,0;0,1] := by decide
  have e : (!![0,-1;1,0] : JointM) = !![0,0;1,0] - !![0,1;0,0] := by decide
  rw [← sub_eq_zero, ← map_sub, sub, map_add, map_zsmul, map_zsmul, d, e, map_add, map_sub, a,b]
  simp

theorem singlePair (R : JointM →+ GaussianInt)
    (first : ∀ C, R (knockFirst C) = ⟨0,1⟩ * R C) :
    (∀ C, R (knockSecond C) = ⟨0,1⟩ * R C) ↔
      R (knockFirst (knockSecond (pairM 1 1))) = -R (pairM 1 1) := by
  constructor
  · intro h
    apply (diagonalIff R (map_neg R)).mpr
    intro C
    rw [first,h]
  intro u C
  have d : R !![0,0;0,1] = -R !![1,0;0,0] := u
  have t : R !![0,0;0,1] = ⟨0,1⟩ * R !![0,1;0,0] := first !![0,1;0,0]
  have s : R !![0,0;1,0] = ⟨0,1⟩ * R !![1,0;0,0] := first !![1,0;0,0]
  have a : R !![0,0;1,0] = R !![0,1;0,0] := by
    apply mul_left_cancel₀ (show (⟨0,1⟩ : GaussianInt) ≠ 0 by decide)
    rw [s,← mul_assoc,show (⟨0,1⟩ : GaussianInt) * ⟨0,1⟩ = -1 by decide,neg_one_mul,← t,d]
  rw [← (twoTests R).mpr ⟨a,d⟩ C,first]

theorem control :
    let basePair := pairM 1 1
    productReading basePair = 1 ∧ conjReading basePair = 1 ∧
    productReading (knockFirst (knockSecond basePair)) = -1 ∧
    conjReading (knockFirst (knockSecond basePair)) = 1 := by
  decide

end Seeker.Sign230
