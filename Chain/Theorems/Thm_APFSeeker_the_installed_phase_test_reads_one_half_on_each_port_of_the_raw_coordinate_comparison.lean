/-
APF Foundation Ledger — private research, Seeker 317
name: APFSeeker_the_installed_phase_test_reads_one_half_on_each_port_of_the_raw_coordinate_comparison
title: The exact phase test on the real coordinate presentation of the reached data has two equal mathematical readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 231 and 231A, 232, 233, 261, 307, Sib 626 and master f40a662.
statement: The exact phase test on the real coordinate presentation of the reached data has two equal mathematical readings. The original world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_unprojected_comparison_carries_addition_subtraction_and_both_knocks_literally
import Theorems.Thm_APFSib_the_relative_test_as_a_target_the_phase_test_of_the_ways_reads_the_joint_beside_its_turned_copy_nought_before_one_after_for_like_members_nought_for_the_other_sheet

set_option autoImplicit false

namespace Seeker.Compare317

open APFSib.JointSheets APFSib.SumsOfPairs APFSib.NativeTests
open Seeker.Test231 Seeker.Meet317 Seeker.Sheet222
open Seeker.Dispatch (Room)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
noncomputable section

open APFSib.RelativeTest

theorem size (A : JointM) : jread (vector A) 1 = (squares A : ℂ) / 4 := by
  rw [a_joints_reading_of_the_unit_is_its_sum_of_sizes,Fintype.sum_prod_type]
  simp [Fin.sum_univ_two,vector,squares]
  ring

theorem phase (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    let v := vector (joint s.2)
    let y := turnOnWayOne action (knockedSplit v)
    jread v 1 = 1 ∧ wayRead (knockedSplit v) Pph = 0 ∧
    wayRead y (1 - Pph) = (1 / 4) * jread (vector (port (last s) false)) 1 ∧
    wayRead y Pph = (1 / 4) * jread (vector (port (last s) true)) 1 ∧
    wayRead y (1 - Pph) = 1 / 2 ∧ wayRead y Pph = 1 / 2 := by
  intro v y
  obtain ⟨l,r,_⟩ := retain s h
  obtain ⟨a,b,d⟩ := atRead s h
  obtain ⟨f,g⟩ := after_a_step_on_way_one_the_ways_read_the_joint_beside_its_turned_copy
    action homogeneous (vector (joint s.2))
  rw [turn,(sums _ _).1,← l] at f
  rw [turn,(sums _ _).2,← r] at g
  refine ⟨?_,before_any_turn_the_phase_test_of_the_ways_reads_nought v,f,g,f.trans ?_,g.trans ?_⟩
  · unfold v
    rw [size,a]
    norm_num
  · rw [size,b]
    norm_num
  · rw [size,d]
    norm_num
end

end Seeker.Compare317
