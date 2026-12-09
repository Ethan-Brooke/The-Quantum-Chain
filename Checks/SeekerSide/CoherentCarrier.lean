import RelativeStageCheck
import Definitions.Def_APFSib_TheJointAtAPlaceAsFourComplexNumbersAndTheMatricesOfWhatActsOnIt
import Definitions.Def_APFMark_TwoModulatorsReadAsTheNumberOfAPlaceOfTheGridWorld

set_option autoImplicit false
open APFPaper1.Continuation APFMark.Inside LawsOfForm APFOne.TurnWriter
open APFOne.RelativeRecombination APFPaper5.K3
open APFOne.TicksBeforePair (site)
open APFPaper6.TurnRule3 APFPaper6.TwoWays APFSib.Place Matrix

namespace APFOne.SibCoherentCarrier

/-- Both outputs of each original modulator enter the existing integer encoding
on the first way. The other way is chosen blank. This constructs a carrier
state; it makes no assertion about the grid field's actual incoming value. -/
def joint (x : St gTwo) : Joint2 :=
  (numOfTwo (firstOf x.2) (secondOf x.2), ⟨0,0,0,0⟩)

/-- The complex amplitudes of the two held components in the first two corners. -/
def vector (h : Held2) : Ix → ℂ :=
  fun i => if i.1 = 0 then
    if i.2 = 0 then ⟨h.a1,h.a2⟩ else ⟨h.b1,h.b2⟩
  else 0

private theorem cast_sign (b : Bool) : (signZ b : ℝ) = signOf b := by cases b <;> norm_num [signZ, signOf]

theorem carrier_on_the_original (x : St gTwo) :
    toC (joint x) = vector (represented x) := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [toC, cpart, joint, numOfTwo, vector, represented, twoAsHeld, cast_sign] <;> rfl

/-- A relative quarter multiplies only the second occupied corner by i. -/
theorem relative_quarter (h : Held2) (c : Ix) :
    vector (relativeTurn 0 1 h) c =
      (if c = (0,1) then Complex.I else 1) * vector h c := by
  rcases c with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> simp [vector, relativeTurn, Complex.mul_re, Complex.mul_im]

/-- The equal-sum projector on the first way. -/
noncomputable def plus : Matrix Ix Ix ℂ :=
  fun i j => if i.1 = 0 ∧ j.1 = 0 then (2:ℂ)⁻¹ else 0

private theorem numerator (u : Ix → ℂ) :
    wform u (plus *ᵥ u) =
      (((u (0,0)).re + (u (0,1)).re)^2 + ((u (0,0)).im + (u (0,1)).im)^2)/2 := by
  norm_num [wform, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    plus, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.inv_re,
    Complex.inv_im, Complex.normSq_apply, Complex.star_def]
  ring

private theorem denominator (u : Ix → ℂ) :
    wform u u = ∑ i : Ix, ((u i).re ^ 2 + (u i).im ^ 2) := by
  simp [wform, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.mul_re, Complex.star_def, pow_two]

theorem plus_is_effect : IsEffectM plus := by
  intro u
  rw [numerator, denominator]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  constructor
  · positivity
  · nlinarith [sq_nonneg ((u (0,0)).re - (u (0,1)).re),
      sq_nonneg ((u (0,0)).im - (u (0,1)).im),
      sq_nonneg ((u (1,0)).re), sq_nonneg ((u (1,0)).im),
      sq_nonneg ((u (1,1)).re), sq_nonneg ((u (1,1)).im)]

private theorem sign_sq (b : Bool) : (signOf b)^2 = 1 := by cases b <;> norm_num [signOf]

theorem carrier_weight_four (x : St gTwo) : wform (toC (joint x)) (toC (joint x)) = 4 := by
  rw [carrier_on_the_original,denominator]
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_two,vector,represented,twoAsHeld,sign_sq]

theorem equal_sum_on_every_input (x : St gTwo) :
    stateAt (toC (joint x)) plus = Sib263Comparison.equalSumWeight (represented x) := by
  rw [stateAt,carrier_weight_four,numerator,carrier_on_the_original]
  simp [vector,Sib263Comparison.equalSumWeight]
  ring

private def signMarks (turned : Bool) : APFMark.Words.St twoModulators :=
  (fun _ => LawsOfForm.Form.blank, fun j =>
    if j.val = 0 ∨ j.val = 9 ∨ (turned = true ∧ j.val = 13)
    then LawsOfForm.marked else LawsOfForm.Form.blank)

def control (turned : Bool) : St gTwo :=
  FirstPairRecord.start site false (signMarks turned)

theorem responses :
    stateAt (toC (joint (control false))) plus = 1 ∧
    stateAt (toC (joint (control true))) plus = 1/2 := by
  simp only [equal_sum_on_every_input]
  exact Sib263Comparison.equal_sum_on_the_two_controls

end APFOne.SibCoherentCarrier
#print axioms APFOne.SibCoherentCarrier.carrier_on_the_original
#print axioms APFOne.SibCoherentCarrier.relative_quarter
#print axioms APFOne.SibCoherentCarrier.plus_is_effect
#print axioms APFOne.SibCoherentCarrier.carrier_weight_four
#print axioms APFOne.SibCoherentCarrier.equal_sum_on_every_input
#print axioms APFOne.SibCoherentCarrier.responses
