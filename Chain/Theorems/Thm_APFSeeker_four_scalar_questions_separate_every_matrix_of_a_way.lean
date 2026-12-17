/-
APF Foundation Ledger — private research, Seeker 221
name: APFSeeker_four_scalar_questions_separate_every_matrix_of_a_way
title: The two side readings and the first side after one and two turns separate all matrices
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 v2.31 and Supplement v7.33, rows 1588, 1660, 2273 and 2277, Builder 484.
statement: The two side readings and the first side after one and two turns separate all matrices. The scope is the indicated typed action and observation family.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_FourSideWeightsOnAnOriginalTwoGaussianNumber
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Seeker.Read221

open APFTwoG APFOne.Choi APFSib.Place APFSib.KFiveTarget Matrix Complex
open APFTwoG.Place (cpart)
open APFTwoG.MarkWorld (relay partOn)

theorem one (X : M) :
    conjL relayM X 0 0 = X 0 0 + X 1 1 + I * (X 1 0 - X 0 1) := by
  change (relayM * X * relayMᴴ) 0 0 = _
  simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  simp [relayM]
  apply Complex.ext <;> simp <;> ring

theorem two (X : M) :
    conjL relayM (conjL relayM X) 0 0 =
      2 * (X 0 0 + X 1 1 + X 1 0 + X 0 1) := by
  change (relayM * (relayM * X * relayMᴴ) * relayMᴴ) 0 0 = _
  simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  simp [relayM]
  apply Complex.ext <;> simp <;> ring

/-- No positivity, Hermitian condition or trace constraint on X or Y. -/
theorem separates {X Y : M} (p : X 0 0 = Y 0 0) (q : X 1 1 = Y 1 1)
    (u : conjL relayM X 0 0 = conjL relayM Y 0 0)
    (v : conjL relayM (conjL relayM X) 0 0 = conjL relayM (conjL relayM Y) 0 0) :
    X = Y := by
  rw [one, one, p, q] at u
  rw [two, two, p, q] at v
  have d := mul_left_cancel₀ I_ne_zero (add_left_cancel u)
  have s := mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) v
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact p
  · change X 0 1 = Y 0 1
    linear_combination s / 2 - d / 2
  · change X 1 0 = Y 1 0
    linear_combination s / 2 + d / 2
  · exact q

theorem unique {X Y : M} {q : NumG} (a : Matches X q) (b : Matches Y q) : X = Y :=
  separates (a.1.trans b.1.symm) (a.2.1.trans b.2.1.symm)
    (a.2.2.1.trans b.2.2.1.symm) (a.2.2.2.trans b.2.2.2.symm)

end Seeker.Read221
