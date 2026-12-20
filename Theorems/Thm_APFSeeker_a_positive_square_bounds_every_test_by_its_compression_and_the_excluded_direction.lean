/-
APF Foundation Ledger — private research, Seeker 313
name: APFSeeker_a_positive_square_bounds_every_test_by_its_compression_and_the_excluded_direction
title: A matrix square controls the off-diagonal terms of every effect relative to a projection
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, master 35114ec.
statement: A matrix square controls the off-diagonal terms of every effect relative to a projection. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_prepared_direction_compresses_every_effect_to_its_value_on_the_unit_number
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace Seeker.Odds313
open Matrix
open scoped ComplexOrder
open APFSib.K2Readout (state states_determine_the_order)
open APFSib.TheFarEndAtTheEnds
variable {n : ℕ}

theorem square {P A : Mx n} (hh : Pᴴ = P) (pp : P * P = P) (d : ℝ) :
    let Q := 1 - P
    let B := (1+d) • P - 1
    Bᴴ * A * B + (1+d) • (Qᴴ * (1-A) * Q) =
      (1+d) • (d • (P * A * P) + Q) - d • A := by
  dsimp
  rw [conjTranspose_sub,conjTranspose_smul,star_trivial,hh,conjTranspose_one,
    conjTranspose_sub,hh,conjTranspose_one]
  simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,pp]
  module

theorem estimate (x : OccSt n) {A : Mx n} (a : valid A)
    {d : ℝ} (hd : 0 < d) :
    ((d * state x.1 A) • ray x + (1 - ray x) - (d / (1+d)) • A).PosSemidef := by
  obtain ⟨hh,pp,_,_⟩ := rayData x
  have hd' : 0 < 1+d := by positivity
  have b := a.1.conjTranspose_mul_mul_same ((1+d) • ray x - 1)
  have c := a.2.conjTranspose_mul_mul_same (1 - ray x)
  have proof := (b.add (c.smul hd'.le)).smul (inv_nonneg.mpr hd'.le)
  rw [square hh pp d,smul_sub,inv_smul_smul₀ hd'.ne',compression x a.1,smul_smul,smul_smul,
    mul_comm (1+d)⁻¹,← div_eq_mul_inv] at proof
  exact proof

end Seeker.Odds313
