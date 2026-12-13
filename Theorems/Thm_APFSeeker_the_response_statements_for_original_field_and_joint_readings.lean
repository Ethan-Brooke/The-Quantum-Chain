/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_the_response_statements_for_original_field_and_joint_readings
title: Response in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, Response141.lean and its original source and build records.
statement: Independent unitary changes at the output and input cannot change this full response statistic. Only the indicated one-sided identities are required.
-/
import Definitions.Def_APFSeeker_TheResponseForOriginalFieldAndJointReadings

set_option autoImplicit false

namespace Seeker.Response141

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFOne.SibsCarryingByComplexMultiples

open APFOne.AWaysCarrying APFOne.TheHandOfAPlace APFOne.TheKnockTellsTheCell

open Seeker.TubeAcross141 (zero adjacent)

open Matrix

open scoped Matrix

private theorem first (i : Fin 4) : field (site i) ⟨1,0,0,0⟩ =
    (![⟨2,2,-1,1⟩,⟨-1,1,0,0⟩,⟨0,0,-1,-1⟩,⟨-1,-1,0,0⟩] : Fin 4 → Num4) i := by
  fin_cases i <;> decide

private theorem second (i : Fin 4) : field (site i) ⟨0,0,1,0⟩ =
    (![⟨0,4,-1,-1⟩,⟨-1,3,0,0⟩,⟨-2,2,1,-1⟩,⟨1,3,0,0⟩] : Fin 4 → Num4) i := by
  fin_cases i <;> decide

private theorem readBoth (a : V3) : response a =
    pack (field a ⟨1,0,0,0⟩) (field a ⟨0,0,1,0⟩) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem totalOf (i : Fin 4) : total (response (site i)) = if i = 0 then 28 else 12 := by
  rw [readBoth,first,second]
  fin_cases i <;> apply Complex.ext <;>
    norm_num [total,pack,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.conjTranspose_apply, partC,toC,Complex.mul_re,Complex.mul_im]

theorem totals : total (response zero) = 28 ∧ ∀ j, total (response (adjacent j)) = 12 := by
  refine ⟨totalOf 0,?_⟩
  intro j
  fin_cases j
  · exact totalOf 1
  · exact totalOf 2
  · exact totalOf 3

/-- Independent unitary changes at the output and input cannot change this full
    response statistic. Only the indicated one-sided identities are required. -/
theorem invariant (M leftAction V : Matrix (Fin 2) (Fin 2) ℂ)
    (hu : leftActionᴴ * leftAction = 1) (hv : V * Vᴴ = 1) :
    total (leftAction * M * V) = total M := by
  unfold total
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul]
  have eq : Vᴴ * (Mᴴ * leftActionᴴ) * (leftAction * M * V) = Vᴴ * ((Mᴴ * M) * V) := by
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc leftActionᴴ leftAction,hu,one_mul]
  rw [eq,Matrix.trace_mul_comm,Matrix.mul_assoc,hv,mul_one]

theorem noUnitaryEnds (j : Fin 3) :
    ¬ ∃ leftAction V : Matrix (Fin 2) (Fin 2) ℂ, leftActionᴴ * leftAction = 1 ∧ V * Vᴴ = 1 ∧
      response (adjacent j) = leftAction * response zero * V := by
  rintro ⟨leftAction,V,hu,hv,hm⟩
  have h := congrArg total hm
  rw [invariant _ _ _ hu hv,totals.1,totals.2] at h
  norm_num at h

end Seeker.Response141
