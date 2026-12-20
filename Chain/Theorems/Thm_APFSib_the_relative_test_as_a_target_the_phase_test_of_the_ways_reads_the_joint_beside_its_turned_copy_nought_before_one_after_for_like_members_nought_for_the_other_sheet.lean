/-
APF Foundation Ledger — private research, Sib
name: APFSib_the_relative_test_as_a_target_the_phase_test_of_the_ways_reads_the_joint_beside_its_turned_copy_nought_before_one_after_for_like_members_nought_for_the_other_sheet
title: The relative test as a target: the phase test of the ways reads the joint beside its turned copy, nought before, one after for like members, nought for the other sheet
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (20 Dec 12:53). Record 235 (way C). This seat's like-members packet (Closet 9a83bdb) and
 native-tests packet (Closet 4e50153).
status: theorems on supplied definitions and on the packets named. A target for a native run, not a native run.
statement:
 1. The phase test of the ways reads one half of the K2 reading of (way 0 + i way 1); its complement reads one half
    of that of (way 0 - i way 1).
 2. Before any turn, the joint split with one knock reads nought on the phase test of the ways, whatever the joint.
 3. After a step F that commutes with numbers is made on way 1, the complement reads a quarter of the joint beside
    its turned copy, v + F v, and the phase test a quarter of v - F v.
 4. For like members (a step turning both members on every pair), the complement reads nought: the joint beside its
    turned copy leaves nothing; the phase test reads the joint's reading of the unit.
 5. On the other sheet the phase test reads nought and the complement the joint's reading of the unit.
 6. So for a joint that reads the unit as one, the phase test of the ways answers nought before, one after for like
    members and nought after on the other sheet, with certainty in each case.
note: This is the target for a native run of record 235's relative test, asked of the Seeker. Read with a control
 ring in place of the two ways, it is the same arithmetic: the turn of both members kicks back onto the control as a
 half turn for like members and not at all on the other sheet. Each answer is certain (nought or one), so no weight
 need be read as a probability. Not shown: that one joint can be carried on two ways (or meet a control ring) and
 rejoined natively, nor that the turn of both members can be made on one way only; both need two members held
 together at one place, the same open item as the native meeting. No count change is claimed. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Mathlib.Tactic.LinearCombination
import Definitions.Def_APFSib_AJointOnTwoWaysSplitWithOneKnockATurnOnWayOneAndATestOfTheWays
import Theorems.Thm_APFSib_like_members_a_step_turning_both_is_minus_one_on_every_joint_beside_its_turned_copy_a_joint_leaves_nothing_and_the_predictor_sees_the_sign_only_beside

set_option autoImplicit false

namespace APFSib.RelativeTest

open Matrix Complex APFSib.SumsOfPairs APFSib.NativeTests APFSib.LikeMembers

/-- A joint's reading of the unit is its sum of sizes. -/
theorem a_joints_reading_of_the_unit_is_its_sum_of_sizes (u : J → ℂ) :
    jread u 1 = ∑ p : J, star (u p) * u p := by
  simp [jread, dotProduct, one_mulVec]

/-- A joint turned by a number reads its size squared times. -/
theorem a_joint_turned_by_a_number_reads_its_size_squared_times (k : ℂ) (u : J → ℂ) (M : Matrix J J ℂ) :
    jread (k • u) M = star k * k * jread u M := by
  simp only [jread, Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- 1. The phase test of the ways. -/
theorem the_phase_test_of_the_ways_reads_half_of_way_zero_plus_i_way_one (b : Fin 2 → J → ℂ) :
    wayRead b Pph = (1 / 2) * jread (b 0 + I • b 1) 1 := by
  rw [a_joints_reading_of_the_unit_is_its_sum_of_sizes, wayRead, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hI : (star I : ℂ) = -I := Complex.conj_I
  simp only [Fin.sum_univ_two, Pph, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul', hI]
  linear_combination (1 / 2 * star (b 1 p) * b 1 p) * Complex.I_sq

/-- 1. The complement of the phase test, in entries. -/
theorem the_complement_of_the_phase_test_in_entries : 1 - Pph = !![1 / 2, -I / 2; I / 2, 1 / 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Pph] <;> ring

/-- 1. Its complement. -/
theorem the_complement_of_the_phase_test_of_the_ways_reads_half_of_way_zero_less_i_way_one
    (b : Fin 2 → J → ℂ) : wayRead b (1 - Pph) = (1 / 2) * jread (b 0 - I • b 1) 1 := by
  rw [the_complement_of_the_phase_test_in_entries, a_joints_reading_of_the_unit_is_its_sum_of_sizes, wayRead,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hI : (star I : ℂ) = -I := Complex.conj_I
  simp only [Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_sub, star_mul', hI]
  linear_combination (1 / 2 * star (b 1 p) * b 1 p) * Complex.I_sq

/-- 2. Before any turn the phase test of the ways reads nought. -/
theorem before_any_turn_the_phase_test_of_the_ways_reads_nought (v : J → ℂ) :
    wayRead (knockedSplit v) Pph = 0 := by
  rw [the_phase_test_of_the_ways_reads_half_of_way_zero_plus_i_way_one]
  have e : knockedSplit v 0 + I • knockedSplit v 1 = 0 := by
    funext p
    simp only [knockedSplit, cons_val_zero, cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    linear_combination (c * v p) * Complex.I_sq
  rw [e]
  simp [jread]

/-- 3. After a step made on way 1, the complement reads a quarter of the joint beside its turned copy, and the phase
test a quarter of the joint less its turned copy. -/
theorem after_a_step_on_way_one_the_ways_read_the_joint_beside_its_turned_copy (F : (J → ℂ) → (J → ℂ))
    (hF : ∀ (k : ℂ) (w : J → ℂ), F (k • w) = k • F w) (v : J → ℂ) :
    wayRead (turnOnWayOne F (knockedSplit v)) (1 - Pph) = (1 / 4) * jread (v + F v) 1 ∧
      wayRead (turnOnWayOne F (knockedSplit v)) Pph = (1 / 4) * jread (v - F v) 1 := by
  have h0 : turnOnWayOne F (knockedSplit v) 0 = c • v := by simp [turnOnWayOne, knockedSplit]
  have h1 : turnOnWayOne F (knockedSplit v) 1 = (I * c) • F v := by simp [turnOnWayOne, knockedSplit, hF]
  have ep : turnOnWayOne F (knockedSplit v) 0 - I • turnOnWayOne F (knockedSplit v) 1 = c • (v + F v) := by
    rw [h0, h1]; funext p
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linear_combination (-(c * F v p)) * Complex.I_sq
  have em : turnOnWayOne F (knockedSplit v) 0 + I • turnOnWayOne F (knockedSplit v) 1 = c • (v - F v) := by
    rw [h0, h1]; funext p
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linear_combination (c * F v p) * Complex.I_sq
  rw [the_complement_of_the_phase_test_of_the_ways_reads_half_of_way_zero_less_i_way_one,
    the_phase_test_of_the_ways_reads_half_of_way_zero_plus_i_way_one, ep, em,
    a_joint_turned_by_a_number_reads_its_size_squared_times, a_joint_turned_by_a_number_reads_its_size_squared_times,
    lit_value_squared]
  constructor <;> ring

/-- 4. For like members the joint beside its turned copy leaves nothing on the ways. -/
theorem for_like_members_the_complement_reads_nought_and_the_phase_test_the_joints_unit
    (F : (J → ℂ) →+ (J → ℂ)) (h : TurnsBothOnPairs F) (v : J → ℂ) :
    wayRead (turnOnWayOne F (knockedSplit v)) (1 - Pph) = 0 ∧
      wayRead (turnOnWayOne F (knockedSplit v)) Pph = jread v 1 := by
  have hm : ∀ w, F w = -w := a_step_turning_both_members_is_minus_one_on_every_joint F h
  have hF : ∀ (k : ℂ) (w : J → ℂ), F (k • w) = k • F w := by intro k w; rw [hm, hm, smul_neg]
  obtain ⟨e1, e2⟩ := after_a_step_on_way_one_the_ways_read_the_joint_beside_its_turned_copy F hF v
  refine ⟨?_, ?_⟩
  · rw [e1, a_joint_beside_its_turned_copy_leaves_nothing F h v]; simp [jread]
  · rw [e2, hm, sub_neg_eq_add, ← two_smul ℂ v, twice_a_joint_reads_four_times]; ring

/-- 5. On the other sheet the phase test reads nought and the complement the joint's unit. -/
theorem on_the_other_sheet_the_phase_test_reads_nought_and_the_complement_the_joints_unit
    (G : (J → ℂ) →+ (J → ℂ)) (h : TurnsBothOnOtherSheetPairs G) (v : J → ℂ) :
    wayRead (turnOnWayOne G (knockedSplit v)) Pph = 0 ∧
      wayRead (turnOnWayOne G (knockedSplit v)) (1 - Pph) = jread v 1 := by
  have hm : ∀ w, G w = w := on_the_other_sheet_a_step_turning_both_members_changes_no_joint G h
  have hF : ∀ (k : ℂ) (w : J → ℂ), G (k • w) = k • G w := by intro k w; rw [hm, hm]
  obtain ⟨e1, e2⟩ := after_a_step_on_way_one_the_ways_read_the_joint_beside_its_turned_copy G hF v
  refine ⟨?_, ?_⟩
  · rw [e2, hm, sub_self]; simp [jread]
  · rw [e1, hm, ← two_smul ℂ v, twice_a_joint_reads_four_times]; ring

/-- 6. So, for a joint reading the unit as one, the phase test of the ways answers nought before, one after for like
members and nought after on the other sheet. -/
theorem so_the_phase_test_of_the_ways_answers_nought_before_one_for_like_members_and_nought_for_the_other_sheet
    (F G : (J → ℂ) →+ (J → ℂ)) (hF : TurnsBothOnPairs F) (hG : TurnsBothOnOtherSheetPairs G) (v : J → ℂ)
    (hv : jread v 1 = 1) :
    wayRead (knockedSplit v) Pph = 0 ∧ wayRead (turnOnWayOne F (knockedSplit v)) Pph = 1 ∧
      wayRead (turnOnWayOne G (knockedSplit v)) Pph = 0 :=
  ⟨before_any_turn_the_phase_test_of_the_ways_reads_nought v,
    (for_like_members_the_complement_reads_nought_and_the_phase_test_the_joints_unit F hF v).2.trans hv,
    (on_the_other_sheet_the_phase_test_reads_nought_and_the_complement_the_joints_unit G hG v).1⟩

end APFSib.RelativeTest
