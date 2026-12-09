import CoherentCarrier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false
open APFSib.Place Matrix
namespace APFOne.SibCoherentCarrier

/-- A balanced unitary on the two occupied corners. The common phase of
its balanced block lets every matrix entry use rational Cartesian parts. -/
noncomputable def mixer : Matrix Ix Ix ℂ := fun i j =>
  if i.1 = 0 ∧ j.1 = 0 then
    if i.2 = 1 ∧ j.2 = 1 then ⟨-1/2,-1/2⟩ else ⟨1/2,1/2⟩
  else if i = j then 1 else 0

noncomputable def angle (c : Ix) : ℝ := if c = (0,0) then 0 else Real.pi/2

theorem mixer_unitary : mixerᴴ * mixer = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    apply Complex.ext <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      mixer, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im,
      Complex.star_def]

theorem plus_is_stage_target :
    let D : Matrix Ix Ix ℂ := Matrix.diagonal fun c => (Real.cos (angle c) : ℂ)
    mixerᴴ * (D * D) * mixer = plus := by
  dsimp only
  rw [Matrix.diagonal_mul_diagonal]
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    apply Complex.ext <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      mixer, angle, plus, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im, Complex.star_def]

end APFOne.SibCoherentCarrier

#print axioms APFOne.SibCoherentCarrier.mixer_unitary
#print axioms APFOne.SibCoherentCarrier.plus_is_stage_target
