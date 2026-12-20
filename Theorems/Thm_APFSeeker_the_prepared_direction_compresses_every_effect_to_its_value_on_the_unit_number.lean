/-
APF Foundation Ledger — private research, Seeker 313
name: APFSeeker_the_prepared_direction_compresses_every_effect_to_its_value_on_the_unit_number
title: Compressing an effect to a prepared direction gives the original unit reading times that projection
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, master 35114ec.
statement: Compressing an effect to a prepared direction gives the original unit reading times that projection. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_ThePreparedRayAndANormalizedAssignmentOnAtMostThreeOutcomes

set_option autoImplicit false

namespace Seeker.Odds313
open Matrix
open scoped ComplexOrder
open APFSib.K2Readout (state states_determine_the_order)
open APFSib.TheFarEndAtTheEnds
variable {n : ℕ}

theorem realScore (v : Fin n → ℂ) {A : Mx n} (a : A.PosSemidef) :
    (state v A : ℂ) = star v ⬝ᵥ (A *ᵥ v) :=
  Complex.ext rfl (Complex.nonneg_iff.mp (a.dotProduct_mulVec_nonneg v)).2

theorem compression (x : OccSt n) {A : Mx n} (a : A.PosSemidef) :
    ray x * A * ray x = state x.1 A • ray x := by
  rw [ray,vecMulVec_mul,vecMulVec_mul_vecMulVec,← dotProduct_mulVec,
    ← realScore x.1 a]
  ext i j : 1
  simp only [vecMulVec_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]
  rw [mul_left_comm]
  rfl

theorem rayData (x : OccSt n) :
    (ray x)ᴴ = ray x ∧ ray x * ray x = ray x ∧
    valid (ray x) ∧ state x.1 (ray x) = 1 := by
  have a : (ray x)ᴴ = ray x := by rw [ray,conjTranspose_vecMulVec,star_star]
  have b := compression x (A := 1) PosSemidef.one
  rw [mul_one,x.2,one_smul] at b
  have d := posSemidef_conjTranspose_mul_self (1 - ray x)
  rw [conjTranspose_sub,conjTranspose_one,a,sub_mul,one_mul,mul_sub,mul_one,b,sub_self,
    sub_zero] at d
  have e := realScore x.1 (A := 1) PosSemidef.one
  rw [x.2,one_mulVec] at e
  have h : ray x *ᵥ x.1 = x.1 := by
    ext i
    change (x.1 i • star x.1) ⬝ᵥ x.1 = _
    rw [smul_dotProduct,← e,smul_eq_mul,Complex.ofReal_one,mul_one]
  refine ⟨a,b,⟨posSemidef_vecMulVec_self_star _,d⟩,?_⟩
  change (star x.1 ⬝ᵥ (ray x *ᵥ x.1)).re = 1
  rw [h,← e,Complex.ofReal_re]

end Seeker.Odds313
