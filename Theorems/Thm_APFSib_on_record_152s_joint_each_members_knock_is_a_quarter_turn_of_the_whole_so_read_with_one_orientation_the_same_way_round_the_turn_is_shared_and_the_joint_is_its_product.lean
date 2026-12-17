/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-17; not gated, not reviewed)
name: APFSib_on_record_152s_joint_each_members_knock_is_a_quarter_turn_of_the_whole_so_read_with_one_orientation_the_same_way_round_the_turn_is_shared_and_the_joint_is_its_product
title: On record 152's joint, each member's knock is a quarter turn of the whole joint, so read with one orientation
 the same way round the turn is shared and the joint is its product. Side by side, a ring's knock is not
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-17 04:21 Pacific: "Let's", to derive the ruling of 20 November 00:55 (P10:
 "At one place, two things hold pairs of their two numbers and sums of such pairs, with one quarter turn shared
 between them, and nothing more"; "But we should derive it"). The basement as installed (revision 2026-12-13.1):
 "The raw form of the occupant has one orientation, the same in every occupant: it reads its two outputs the same
 way round." P11 (record 165): "The carrier is the raw form of the occupant."
status: theorems on supplied definitions (record 152's joint, Sib's definition file of 16 December). That one
 orientation means one quarter turn of the whole raw form, read the same way round, and that the pair's carrier at
 one place is an occupant's raw form, are this seat's readings, for the Auditor to class and the author to rule.
 Research under record 196; no count change.
statement: in words.
 1. On record 152's joint, each member's knock done twice is the reverse of the whole joint: each is a quarter turn
    of the whole. The two are different, and neither is the other reversed: as it stands the joint has two.
 2. Side by side (two rings, one Gaussian number each), a ring's knock done twice is not the reverse of the whole:
    it leaves the other ring's part as it was. It is not a quarter turn of the whole.
 3. A reading of the joint onto two outputs under which both knocks are one quarter turn read the same way round
    (both times i) is its value on the pair of units times the product reading.
 4. Such a reading forgets which member turned; if it is not nought, it holds alike exactly the joints of one product.
 5. If the two knocks are read as quarter turns of opposite sense, the reading is its value on the pair of units times
    the conjugate reading, and that reading remembers which member turned.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheJointOfTwoOccupantsAsRecord152CountsItPairByPairEachMembersKnockTheProductReadingAndTheScore

set_option autoImplicit false

namespace APFSib.OneOrientation

open APFSib.JointSheets Matrix

/-- 1. Each member's knock done twice is the reverse of the whole joint. -/
theorem each_members_knock_twice_is_the_reverse_of_the_whole_joint (C : JointM) :
    knockFirst (knockFirst C) = -C ∧ knockSecond (knockSecond C) = -C := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [knockFirst, knockSecond])

/-- 1. The two knocks differ, and neither is the other reversed: the joint as counted has two quarter turns. -/
theorem the_joint_as_counted_has_two_quarter_turns_neither_the_others_reverse :
    knockFirst !![1, 0; 0, 0] ≠ knockSecond !![1, 0; 0, 0] ∧
      knockFirst !![1, 0; 0, 0] ≠ -knockSecond !![1, 0; 0, 0] := by
  constructor
  · intro h
    have := congrFun (congrFun h 1) 0
    simp [knockFirst, knockSecond] at this
  · intro h
    have := congrFun (congrFun h 1) 0
    simp [knockFirst, knockSecond] at this

/-- 2. Side by side, a ring's knock done twice leaves the other ring's part as it was: not the reverse. -/
theorem side_by_side_a_rings_knock_twice_is_not_the_reverse_of_the_whole :
    (fun z : GaussianInt × GaussianInt => ((⟨0, 1⟩ : GaussianInt) * z.1, z.2))
      ((fun z : GaussianInt × GaussianInt => ((⟨0, 1⟩ : GaussianInt) * z.1, z.2)) (0, 1)) ≠ -((0, 1) :
        GaussianInt × GaussianInt) := by
  intro h
  have := congrArg (fun z : GaussianInt × GaussianInt => z.2.re) h
  simp at this

/-- 3. Read with one quarter turn the same way round for both members, the joint is read through its product. -/
theorem read_with_both_knocks_as_i_the_reading_is_its_unit_value_times_the_product (R : JointM →+ GaussianInt)
    (h1 : ∀ C, R (knockFirst C) = ⟨0, 1⟩ * R C) (h2 : ∀ C, R (knockSecond C) = ⟨0, 1⟩ * R C) (C : JointM) :
    R C = R !![1, 0; 0, 0] * productReading C := by
  have e10 : R !![0, 0; 1, 0] = ⟨0, 1⟩ * R !![1, 0; 0, 0] := by
    rw [← h1]; congr 1
  have e01 : R !![0, 1; 0, 0] = ⟨0, 1⟩ * R !![1, 0; 0, 0] := by
    rw [← h2]; congr 1
  have e11 : R !![0, 0; 0, 1] = ⟨0, 1⟩ * R !![0, 1; 0, 0] := by
    rw [← h1]; congr 1
  have hdec : C = C 0 0 • !![1, 0; 0, 0] + C 0 1 • !![0, 1; 0, 0] + C 1 0 • !![0, 0; 1, 0] +
      C 1 1 • !![0, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  conv_lhs => rw [hdec]
  rw [map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, e10, e01, e11, e01]
  apply Zsqrtd.ext <;> simp [productReading, zsmul_eq_mul] <;> ring

/-- 4. Such a reading forgets which member turned. -/
theorem read_with_both_knocks_as_i_the_reading_forgets_which_member_turned (R : JointM →+ GaussianInt)
    (h1 : ∀ C, R (knockFirst C) = ⟨0, 1⟩ * R C) (h2 : ∀ C, R (knockSecond C) = ⟨0, 1⟩ * R C) (C : JointM) :
    R (knockFirst C) = R (knockSecond C) := by
  rw [h1, h2]

/-- 4. If it is not nought, it holds alike exactly the joints of one product: nothing more. -/
theorem read_with_both_knocks_as_i_and_not_nought_it_holds_alike_exactly_the_joints_of_one_product
    (R : JointM →+ GaussianInt)
    (h1 : ∀ C, R (knockFirst C) = ⟨0, 1⟩ * R C) (h2 : ∀ C, R (knockSecond C) = ⟨0, 1⟩ * R C)
    (h0 : R !![1, 0; 0, 0] ≠ 0) (C C' : JointM) :
    R C = R C' ↔ productReading C = productReading C' := by
  rw [read_with_both_knocks_as_i_the_reading_is_its_unit_value_times_the_product R h1 h2 C,
    read_with_both_knocks_as_i_the_reading_is_its_unit_value_times_the_product R h1 h2 C']
  constructor
  · intro h
    exact mul_left_cancel₀ h0 h
  · intro h
    rw [h]

/-- 5. Read with the two knocks of opposite sense, the joint is read through the conjugate reading. -/
theorem read_with_the_knocks_of_opposite_sense_the_reading_is_its_unit_value_times_the_conjugate
    (R : JointM →+ GaussianInt)
    (h1 : ∀ C, R (knockFirst C) = ⟨0, 1⟩ * R C) (h2 : ∀ C, R (knockSecond C) = ⟨0, -1⟩ * R C) (C : JointM) :
    R C = R !![1, 0; 0, 0] * conjReading C := by
  have e10 : R !![0, 0; 1, 0] = ⟨0, 1⟩ * R !![1, 0; 0, 0] := by
    rw [← h1]; congr 1
  have e01 : R !![0, 1; 0, 0] = ⟨0, -1⟩ * R !![1, 0; 0, 0] := by
    rw [← h2]; congr 1
  have e11 : R !![0, 0; 0, 1] = ⟨0, 1⟩ * R !![0, 1; 0, 0] := by
    rw [← h1]; congr 1
  have hdec : C = C 0 0 • !![1, 0; 0, 0] + C 0 1 • !![0, 1; 0, 0] + C 1 0 • !![0, 0; 1, 0] +
      C 1 1 • !![0, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  conv_lhs => rw [hdec]
  rw [map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, e10, e01, e11, e01]
  apply Zsqrtd.ext <;> simp [conjReading, zsmul_eq_mul] <;> ring

/-- 5. The conjugate reading remembers which member turned. -/
theorem the_conjugate_reading_remembers_which_member_turned :
    conjReading (knockFirst !![1, 0; 0, 0]) ≠ conjReading (knockSecond !![1, 0; 0, 0]) := by
  intro h
  have := congrArg Zsqrtd.im h
  simp [conjReading, knockFirst, knockSecond] at this

end APFSib.OneOrientation
