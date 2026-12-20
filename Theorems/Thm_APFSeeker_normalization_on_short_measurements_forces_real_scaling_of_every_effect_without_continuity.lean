/-
APF Foundation Ledger — private research, Seeker 313
name: APFSeeker_normalization_on_short_measurements_forces_real_scaling_of_every_effect_without_continuity
title: A short measurement law already fixes all real subdivisions of every effect
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, master 35114ec.
statement: A short measurement law already fixes all real subdivisions of every effect. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_bounded_addition_on_the_unit_interval_fixes_every_real_scale
import Theorems.Thm_APFSeeker_two_and_three_outcome_measurements_force_addition_and_order_on_the_whole_effect_interval

set_option autoImplicit false

namespace Seeker.Odds313
open Matrix
open scoped ComplexOrder
open APFSib.K2Readout (state states_determine_the_order)
open APFSib.TheFarEndAtTheEnds
variable {n : ℕ}

theorem scaleValid {A : Mx n} (a : valid A) {t : ℝ} (p : 0 ≤ t) (q : t ≤ 1) :
    valid (t • A) := by
  refine ⟨a.1.smul p,?_⟩
  have e : 1 - t • A = 1 - A + (1-t) • A := by
    rw [sub_smul,one_smul]
    abel
  rw [e]
  exact a.2.add (a.1.smul (sub_nonneg.mpr q))

theorem scale {W : Mx n → ℝ} (hn : 0 < n) (h : small W) {A : Mx n} (a : valid A)
    {t : ℝ} (p : 0 ≤ t) (q : t ≤ 1) : W (t • A) = t * W A := by
  have b (u : ℝ) (l : 0 ≤ u) (r : u ≤ 1) :
      0 ≤ W (u • A) ∧ W (u • A) ≤ 1 := by
    obtain ⟨z,y,_⟩ := binary hn h (scaleValid a l r)
    exact ⟨z,y⟩
  have c (u v : ℝ) (l : 0 ≤ u) (r : 0 ≤ v) (fit : u + v ≤ 1) :
      W ((u + v) • A) = W (u • A) + W (v • A) := by
    have f := (scaleValid a (add_nonneg l r) fit).2
    rw [add_smul] at f ⊢
    exact combine hn h (a.1.smul l) (a.1.smul r) f
  simpa only [one_smul] using interval (fun u => W (u • A)) b c t p q

theorem unitValue {W : Mx n → ℝ} (hn : 0 < n) (h : small W) : W 1 = 1 := by
  have a : valid (1 : Mx n) := ⟨PosSemidef.one,by rw [sub_self]; exact PosSemidef.zero⟩
  have z := scale hn h a (t := 0) le_rfl zero_le_one
  rw [zero_smul,zero_mul] at z
  have b := (binary hn h a).2.2
  rwa [sub_self,z,add_zero] at b

end Seeker.Odds313
