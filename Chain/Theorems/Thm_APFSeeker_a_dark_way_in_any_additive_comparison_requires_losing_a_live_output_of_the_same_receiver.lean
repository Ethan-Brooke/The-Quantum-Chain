/-
APF Foundation Ledger — private research, Seeker 317
name: APFSeeker_a_dark_way_in_any_additive_comparison_requires_losing_a_live_output_of_the_same_receiver
title: An additive comparison sending the actual turn to the step can darken a way exactly by losing its live output
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 231 and 231A, 232, 233, 261, 307, Sib 626 and master f40a662.
statement: An additive comparison sending the actual turn to the step can darken a way exactly by losing its live output. The original world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_installed_phase_test_reads_one_half_on_each_port_of_the_raw_coordinate_comparison

set_option autoImplicit false

namespace Seeker.Compare317

open APFSib.JointSheets APFSib.SumsOfPairs APFSib.NativeTests
open Seeker.Test231 Seeker.Meet317 Seeker.Sheet222
open Seeker.Dispatch (Room)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
noncomputable section

open APFSib.RelativeTest

theorem unitZero (v : J → ℂ) : jread v 1 = 0 ↔ v = 0 := by
  rw [a_joints_reading_of_the_unit_is_its_sum_of_sizes]
  simp only [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_sum,
    Complex.ofReal_eq_zero]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (v i))]
  simp [funext_iff]

theorem darkIff (s : Room) (h : ∀ j, held (context89 s.2 j))
    (L : JointM →+ (J → ℂ)) (F : (J → ℂ) → (J → ℂ))
    (scale : ∀ (k : ℂ) (v : J → ℂ), F (k • v) = k • F v)
    (stepAt : F (L (joint s.2)) = L (twice (joint s.2))) :
    let y := turnOnWayOne F (knockedSplit (L (joint s.2)))
    (wayRead y (1 - Pph) = 0 ↔ L (port (last s) false) = 0) ∧
    (wayRead y Pph = 0 ↔ L (port (last s) true) = 0) := by
  intro y
  obtain ⟨p,q,_⟩ := retain s h
  obtain ⟨a,b⟩ := after_a_step_on_way_one_the_ways_read_the_joint_beside_its_turned_copy
    F scale (L (joint s.2))
  rw [a,b,stepAt,p,q,map_add,map_sub]
  have k : (1 / 4 : ℂ) ≠ 0 := by norm_num
  simp only [mul_eq_zero,k,false_or,unitZero,and_self]

theorem faithful (s : Room) (h : ∀ j, held (context89 s.2 j))
    (L : JointM →+ (J → ℂ)) (inj : Function.Injective L)
    (F : (J → ℂ) → (J → ℂ)) (scale : ∀ (k : ℂ) (v : J → ℂ), F (k • v) = k • F v)
    (stepAt : F (L (joint s.2)) = L (twice (joint s.2))) :
    let y := turnOnWayOne F (knockedSplit (L (joint s.2)))
    wayRead y (1 - Pph) ≠ 0 ∧ wayRead y Pph ≠ 0 := by
  intro y
  obtain ⟨a,b⟩ := darkIff s h L F scale stepAt
  obtain ⟨_,_,u,v⟩ := retain s h
  constructor
  · intro zero
    have bad := inj ((a.mp zero).trans (map_zero L).symm)
    rw [bad] at u
    norm_num [minor] at u
  · intro zero
    have bad := inj ((b.mp zero).trans (map_zero L).symm)
    rw [bad] at v
    norm_num [minor] at v
end

end Seeker.Compare317