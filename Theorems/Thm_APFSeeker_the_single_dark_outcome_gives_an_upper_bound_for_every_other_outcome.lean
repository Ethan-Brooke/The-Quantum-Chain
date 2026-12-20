/-
APF Foundation Ledger — private research, Seeker 313
name: APFSeeker_the_single_dark_outcome_gives_an_upper_bound_for_every_other_outcome
title: One excluded direction bounds every weight of any short measurement law by the prepared score
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, master 35114ec.
statement: One excluded direction bounds every weight of any short measurement law by the prepared score. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_normalization_on_short_measurements_forces_real_scaling_of_every_effect_without_continuity
import Theorems.Thm_APFSeeker_a_positive_square_bounds_every_test_by_its_compression_and_the_excluded_direction

set_option autoImplicit false

namespace Seeker.Odds313
open Matrix
open scoped ComplexOrder
open APFSib.K2Readout (state states_determine_the_order)
open APFSib.TheFarEndAtTheEnds
variable {n : ℕ}

theorem stateBounds (x : OccSt n) {A : Mx n} (a : valid A) :
    0 ≤ state x.1 A ∧ state x.1 A ≤ 1 := by
  have low := ((states_determine_the_order _).mp a.1).2 x.1
  have up := ((states_determine_the_order _).mp a.2).2 x.1
  rw [map_sub,x.2] at up
  exact ⟨low,sub_nonneg.mp up⟩

theorem upper {W : Mx n → ℝ} (hn : 0 < n) (h : small W)
    (x : OccSt n) (dark : W (1 - ray x) = 0) {A : Mx n} (a : valid A) :
    W A ≤ state x.1 A := by
  by_contra! lt
  let p := state x.1 A
  have b : 0 ≤ p ∧ p ≤ 1 := stateBounds x a
  have l : p < W A := lt
  let d := (W A - p) / 2
  have f := (binary hn h a).2.1
  have hd : 0 < d := by unfold d; linarith
  have du : d ≤ 1 := by unfold d; linarith [b.1]
  have dp : 0 ≤ d*p := mul_nonneg hd.le b.1
  have up : d*p ≤ 1 := (mul_le_of_le_one_right hd.le b.2).trans du
  have unit := (rayData x).2.2.1
  have mark := (binary hn h unit).2.2
  rw [dark,add_zero] at mark
  have left := scaleValid unit dp up
  have right := (flipValid unit).1
  have sum : valid ((d*p) • ray x + (1-ray x)) := by
    refine ⟨left.1.add right,?_⟩
    rw [show 1 - ((d*p) • ray x + (1-ray x)) = (1-d*p) • ray x by
      rw [sub_smul,one_smul]; abel]
    exact unit.1.smul (sub_nonneg.mpr up)
  have ht : 0 < 1+d := by linarith
  have lo := div_nonneg hd.le ht.le
  have hi : d / (1+d) ≤ 1 := (div_le_one ht).mpr (by linarith)
  have cmp := monotone hn h (a.1.smul lo) sum (estimate x a hd)
  rw [combine hn h left.1 right sum.2,dark,add_zero,scale hn h unit dp up,
    mark,mul_one,scale hn h a lo hi] at cmp
  rw [div_mul_eq_mul_div] at cmp
  have h1 := (div_le_iff₀ ht).mp cmp
  have h2 : W A ≤ p * (1+d) :=
    (mul_le_mul_iff_right₀ hd).mp (by simpa [mul_assoc] using h1)
  have h3 : p * d ≤ d := mul_le_of_le_one_left hd.le b.2
  have h4 : W A ≤ p+d := by linarith
  unfold d at h4
  linarith

end Seeker.Odds313
