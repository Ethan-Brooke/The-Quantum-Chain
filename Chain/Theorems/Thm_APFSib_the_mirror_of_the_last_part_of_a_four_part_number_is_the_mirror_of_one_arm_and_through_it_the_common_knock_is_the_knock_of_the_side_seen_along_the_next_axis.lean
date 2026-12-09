/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_the_mirror_of_the_last_part_of_a_four_part_number_is_the_mirror_of_one_arm_and_through_it_the_common_knock_is_the_knock_of_the_side_seen_along_the_next_axis
title: The builder's mirror of 19 November, which reverses the last part of a four-part number, is the mirror of
 one arm alone. Through it the common knock is the common knock on one arm and its reverse on the other, which
 is the knock of the side seen along the next axis
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-03 22:07 Pacific: "Make some room in the project by adding to the
 archive and proceed", to this seat's next step: the hand, read against what is on file from 20 November. A
 direction, NOT a ruling. The builder's Def_APFPaper6_JoinedHands (mirrorZ) and Def_APFPaper6_TurnRule3 (Num4),
 imported and not changed. This seat's file of today on the knock of the side on two arms, imported.
status: SUPPLIED definitions under it (the two arms, the three axes in place, the builder's four-part number).
 Statements 1 to 5 are identities of tables of whole numbers read as reals. That the four parts of a way's
 number are the two parts on each of two arms is the reading of the builder's bridge definition of 28 November
 (cpart); it is NOT typed here.
statement: in words. (1) On the four parts of a number, the mirror of the last part is one table: the fourth
 part is reversed and the rest are kept. (2) That table is doing nothing on the first arm and the mirror on the
 second arm. (3) The common knock, taken through that mirror, is the common knock on the first arm less the
 common knock on the second. (4) So the knock of the side, seen along the next axis, is the common knock taken
 through the mirror of the last part. (5) The mirror of both arms is the mirror of the first arm after the
 mirror of the last part, and the two mirrors have different sums down the diagonal: 2 and 0.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_on_two_arms_the_knock_of_the_side_goes_with_the_common_knock_and_seen_along_the_next_axis_it_is_the_common_knock_on_one_arm_and_its_reverse_on_the_other
import Definitions.Def_APFPaper6_JoinedHands

set_option autoImplicit false

namespace APFSib.MirrorOfOneArm

open Matrix APFSib.ChainJoined APFSib.ThreeAxes APFSib.SideKnockOnTwoArms APFPaper6.TurnRule3

/-- 1. On the four parts, the mirror of the last part is one table. -/
theorem on_the_four_parts_the_mirror_of_the_last_part_is_one_table (q : Num4) :
    (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] : Matrix (Fin 4) (Fin 4) ℝ)
        *ᵥ ![(q.r : ℝ), (q.x : ℝ), (q.y : ℝ), (q.z : ℝ)]
      = ![((mirrorZ q).r : ℝ), ((mirrorZ q).x : ℝ), ((mirrorZ q).y : ℝ), ((mirrorZ q).z : ℝ)] := by
  ext i
  fin_cases i <;> simp [mirrorZ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- 2. That table is doing nothing on the first arm and the mirror on the second arm. -/
theorem the_mirror_of_the_last_part_is_doing_nothing_on_the_first_arm_and_the_mirror_on_the_second :
    (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] : Proc)
      = onArm₁ + !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] * onArm₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [onArm₁, onArm₂]

/-- 3. The common knock through the mirror of the last part. -/
theorem through_the_mirror_of_the_last_part_the_common_knock_is_the_common_knock_on_the_first_arm_less_that_on_the_second :
    (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] : Proc) * knockBoth
        * !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]
      = knockBoth * onArm₁ - knockBoth * onArm₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, knockBoth, onArm₁, onArm₂]

/-- 4. Seen along the next axis, the knock of the side is the common knock through that mirror. -/
theorem seen_along_the_next_axis_the_knock_of_the_side_is_the_common_knock_through_the_mirror_of_the_last_part :
    (meetAndPart * (onArm₁ + knockBoth * onArm₂))
        * !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]
      = ((!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] : Proc) * knockBoth
          * !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1])
        * (meetAndPart * (onArm₁ + knockBoth * onArm₂)) := by
  rw [through_the_mirror_of_the_last_part_the_common_knock_is_the_common_knock_on_the_first_arm_less_that_on_the_second]
  exact seen_along_the_next_axis_the_knock_of_the_side_is_the_common_knock_on_the_first_arm_and_its_reverse_on_the_second

/-- 5. The two mirrors are not one: the mirror of both arms is the mirror of the first arm after the mirror of
the last part, and their sums down the diagonal differ. -/
theorem the_mirror_of_both_arms_is_the_mirror_of_the_first_arm_after_that_of_the_last_part_and_the_two_differ_down_the_diagonal :
    (!![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] : Proc)
        = !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
          * !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]
      ∧ Matrix.trace (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] : Proc) = 2
      ∧ Matrix.trace (!![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] : Proc) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  · simp [Matrix.trace, Fin.sum_univ_four]; norm_num
  · simp [Matrix.trace, Fin.sum_univ_four]

end APFSib.MirrorOfOneArm
