/-
APF Foundation Ledger — private research, Seeker 313
name: APFSeeker_the_dark_complement_reads_the_squared_cross_difference_of_the_two_unit_pairs
title: The exact complementary effect reads the squared determinant of the two unit numbers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, master 35114ec.
statement: The exact complementary effect reads the squared determinant of the two unit numbers. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_excluded_outcome_fixes_all_weights_of_all_measurements_on_the_original_fragment
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Seeker.Odds313
open Matrix
open scoped ComplexOrder
open APFSib.K2Readout (state states_determine_the_order)
open APFSib.TheFarEndAtTheEnds
variable {n : ℕ}

theorem crossScore (x y : OccSt 2) :
    state y.1 (1 - ray x) =
      Complex.normSq (x.1 0 * y.1 1 - x.1 1 * y.1 0) := by
  have h := (rayData x).2.2.1
  apply Complex.ofReal_injective
  rw [map_sub,Complex.ofReal_sub,realScore y.1 (A := 1) PosSemidef.one,
    realScore y.1 h.1,← Complex.mul_conj]
  have e : star x.1 ⬝ᵥ x.1 = 1 := by
    have g := realScore x.1 (A := 1) PosSemidef.one
    rw [x.2,one_mulVec,Complex.ofReal_one] at g
    exact g.symm
  rw [one_mulVec]
  nth_rw 1 [← one_mul (star y.1 ⬝ᵥ y.1),← e]
  simp only [ray,dotProduct,mulVec,vecMulVec_apply,Fin.sum_univ_two,Pi.star_apply,
    Complex.star_def,map_sub,map_mul]
  ring

end Seeker.Odds313
