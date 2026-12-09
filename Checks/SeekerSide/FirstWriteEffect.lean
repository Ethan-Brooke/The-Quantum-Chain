import NativePreparation

set_option autoImplicit false
set_option maxHeartbeats 2000000
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFSib.Place Matrix

namespace APFOne.FirstWriteEffect

/-- Native four-corner coherent analyser. S=(0,1,-1,0) is kept by the original
opposed writer and D=(1,0,0,1) is discarded. The output is (a+b)S/2+(a-b)D/2. -/
noncomputable def analyse (a b : ℂ) (c : Ix) : ℂ :=
  if c.1 = c.2 then (a-b)/2 else if c.1 = 0 then (a+b)/2 else -(a+b)/2

theorem analyse_linear (k a b a' b' : ℂ) (c : Ix) :
    analyse (k*a+a') (k*b+b') c = k * analyse a b c + analyse a' b' c := by
  unfold analyse
  split_ifs <;> ring

/-- A four-corner unitary extension. Its first two columns perform the
analyser on the two occupied native corners. -/
noncomputable def basisChange : Matrix Ix Ix ℂ := fun c j =>
  if j.1 = 0 then
    if c.1 = c.2 then (if j.2 = 0 then 1/2 else -(1/2))
    else (if c.1 = 0 then 1/2 else -(1/2))
  else if c.1 = c.2 then (if c.1 = j.2 then 1/2 else -(1/2)) else 1/2

theorem basisChange_unitary : basisChangeᴴ * basisChange = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    apply Complex.ext <;>
    norm_num [basisChange,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,Complex.star_def]

theorem basisChange_on_source (a b : ℂ) :
    basisChange *ᵥ (fun j : Ix => if j.1 = 0 then (if j.2 = 0 then a else b) else 0) = analyse a b := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [basisChange,analyse,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring

private theorem native_diagonal (u : Ix → ℂ) :
    pairM false *ᵥ u = fun c => if c.1 = c.2 then 0 else u c := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [pairM, makingM, firstM, secondM, sideM, ix, mulVec, dotProduct,
      Fintype.sum_prod_type, Matrix.mul_apply, Matrix.one_apply, single]

private theorem form_components (u v : Ix → ℂ) :
    wform u v = ∑ c, ((u c).re * (v c).re + (u c).im * (v c).im) := by
  simp [wform, dotProduct, Complex.mul_re]

theorem analyse_isometric (a b : ℂ) :
    wform (analyse a b) (analyse a b) = Complex.normSq a + Complex.normSq b := by
  rw [form_components]
  norm_num [analyse, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.normSq_apply]
  ring

theorem analysed_pair_effect (a b : ℂ) :
    stateAt (analyse a b) (pairM false) =
      (Complex.normSq (a+b)/2) / (Complex.normSq a + Complex.normSq b) := by
  rw [stateAt, analyse_isometric, native_diagonal]
  congr 1
  rw [form_components]
  norm_num [analyse, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.normSq_apply]
  ring

/-- Integral ray representatives with the exact singlet on the retained corners. -/
def loaded (turned : Bool) : Joint2 :=
  if turned then (⟨0,-1,1,0⟩,⟨-1,0,0,-1⟩) else singlet

theorem gain_loaded (b : Bool) : gainPair false (loaded b) = singlet := by
  cases b <;> rfl

theorem exact_preimage (j : Joint2) :
    gainPair false j = singlet ↔
      j.1.y = 1 ∧ j.1.z = 0 ∧ j.2.r = -1 ∧ j.2.x = 0 := by
  rcases j with ⟨⟨a,b,c,d⟩,⟨e,f,g,h⟩⟩
  simp [gainPair,singlet,and_assoc]

/-- These projective representatives are obtained from one linear isometry of
the two actual input amplitudes. Reference scaling has squared modulus two. -/
theorem analyse_on_the_controls (b : Bool) (c : Ix) :
    let x := SibCoherentCarrier.control b
    let v := toC (SibCoherentCarrier.joint x)
    analyse (v (0,0)) (v (0,1)) c =
      (if b then Complex.I else 1 + Complex.I) * toC (loaded b) c := by
  have values : SibCoherentCarrier.joint (SibCoherentCarrier.control b) =
      (⟨1,1,if b then -1 else 1,1⟩,⟨0,0,0,0⟩) := by cases b <;> rfl
  dsimp only
  rw [values]
  rcases c with ⟨i,j⟩
  cases b <;> fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> norm_num [analyse,toC,cpart,loaded,singlet,Complex.mul_re,Complex.mul_im]

/-- A ratio of squared norms, evaluated with the installed native pair effect. -/
theorem ratios (b : Bool) :
    stateAt (toC (loaded b)) (pairM false) = (if b then (1/2 : ℝ) else 1) := by
  rw [stateAt,native_diagonal]
  cases b <;> norm_num [loaded,singlet,toC,cpart,wform,dotProduct,Fintype.sum_prod_type,
    Fin.sum_univ_two,Complex.mul_re,Complex.star_def]

theorem stipulated_effect_is_equal_sum (b : Bool) :
    stateAt (toC (loaded b)) (pairM false) =
      NativePreparation.equalSum (NativePreparation.original (SibCoherentCarrier.control b)) := by
  cases b
  · exact (ratios false).trans NativePreparation.native_responses.1.symm
  · exact (ratios true).trans NativePreparation.native_responses.2.symm

theorem weights_and_guards (b : Bool) :
    jweight (loaded b) = (if b then 4 else 2) ∧ jweight (gainPair false (loaded b)) = 2 ∧
    pairOpen false (loaded b) ∧ (pairOpen true (loaded b) ↔ b = true) := by
  cases b <;> unfold pairOpen <;> decide +kernel

/-- The complementary write keeps diagonal corners. It never reaches the
original named opposed-pair intermediate, even when its guard is open. -/
theorem complementary_write_misses_singlet (j : Joint2) : gainPair true j ≠ singlet := by
  intro h
  have e := congrArg (fun q : Joint2 => q.1.y) h
  norm_num [gainPair,singlet] at e

theorem equal_raw_weight_obstruction (j k : Joint2)
    (h₁ : gainPair false j = singlet) (h₂ : gainPair false k = singlet)
    (hw : jweight j = jweight k) :
    ((jweight (gainPair false j) : ℝ) / jweight j) =
      (jweight (gainPair false k) : ℝ) / jweight k := by simp only [h₁,h₂,hw]

open APFMark.Inside APFOne.RelativeRead APFOne.TurnWriter

/-- Phase-sensitive integral representatives on the four relative corners. -/
def fromSigns (a b : Outputs) : Joint2 :=
  if b = a then singlet
  else if b = (!a.1,!a.2) then (⟨1,0,0,0⟩,⟨0,0,1,0⟩)
  else if b = RelativeRead.quarter a then loaded true else (⟨0,1,1,0⟩,⟨-1,0,0,1⟩)

def phasePreparation (x : APFOne.St gTwo) : Joint2 :=
  fromSigns (outs (firstOf x.2)) (outs (secondOf x.2))

theorem prepared_controls (b : Bool) :
    phasePreparation (SibCoherentCarrier.control b) = loaded b := by cases b <;> rfl

/-- The suppressed scalar is nonzero even for an exactly destructive input,
where the representative lies entirely in the complementary parity sector. -/
noncomputable def amplitude (a : Outputs) : ℂ := ⟨signOf a.1,signOf a.2⟩

noncomputable def rayScalar (a b : Outputs) : ℂ :=
  if b = (!a.1,!a.2) then amplitude a else (amplitude a + amplitude b) / 2

private theorem ray_scalar_ne (a b : Outputs) : rayScalar a b ≠ 0 := by
  obtain ⟨u,v⟩ := a
  obtain ⟨x,y⟩ := b
  cases u <;> cases v <;> cases x <;> cases y <;>
    norm_num [rayScalar,amplitude,signOf,Complex.ext_iff]

theorem phase_table_preserves_ray (a b : Outputs) :
    rayScalar a b ≠ 0 ∧
    ∀ c, analyse (amplitude a) (amplitude b) c = rayScalar a b * toC (fromSigns a b) c := by
  refine ⟨ray_scalar_ne a b,?_⟩
  rintro ⟨i,j⟩
  obtain ⟨u,v⟩ := a
  obtain ⟨x,y⟩ := b
  cases u <;> cases v <;> cases x <;> cases y <;> fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [amplitude,analyse,rayScalar,fromSigns,RelativeRead.quarter,signOf,toC,cpart,loaded,singlet,
      Complex.mul_re,Complex.mul_im]

private theorem sign_table_effect (a b : Outputs) :
    stateAt (toC (fromSigns a b)) (pairM false) =
      ((signOf a.1 + signOf b.1)^2 + (signOf a.2 + signOf b.2)^2) / 8 := by
  rw [stateAt,native_diagonal,form_components,form_components]
  obtain ⟨u,v⟩ := a
  obtain ⟨x,y⟩ := b
  cases u <;> cases v <;> cases x <;> cases y <;>
    norm_num [fromSigns,RelativeRead.quarter,signOf,toC,cpart,loaded,singlet,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem original_signs_to_pair_effect (x : APFOne.St gTwo) :
    stateAt (toC (phasePreparation x)) (pairM false) =
      NativePreparation.equalSum (NativePreparation.original x) := by
  rw [NativePreparation.original_response, SibCoherentCarrier.equal_sum_on_every_input]
  exact sign_table_effect _ _

theorem full_task_threshold (a b : Outputs) :
    (pairOpen false (fromSigns a b) ↔ b ≠ (!a.1,!a.2)) ∧
    (b ≠ (!a.1,!a.2) → gainPair false (fromSigns a b) = singlet) := by
  obtain ⟨u,v⟩ := a
  obtain ⟨x,y⟩ := b
  cases u <;> cases v <;> cases x <;> cases y <;> unfold pairOpen <;> decide +kernel

end APFOne.FirstWriteEffect

#print axioms APFOne.FirstWriteEffect.basisChange_unitary
#print axioms APFOne.FirstWriteEffect.basisChange_on_source
#print axioms APFOne.FirstWriteEffect.analyse_linear
#print axioms APFOne.FirstWriteEffect.analyse_isometric
#print axioms APFOne.FirstWriteEffect.analysed_pair_effect
#print axioms APFOne.FirstWriteEffect.exact_preimage
#print axioms APFOne.FirstWriteEffect.analyse_on_the_controls
#print axioms APFOne.FirstWriteEffect.stipulated_effect_is_equal_sum
#print axioms APFOne.FirstWriteEffect.weights_and_guards
#print axioms APFOne.FirstWriteEffect.complementary_write_misses_singlet
#print axioms APFOne.FirstWriteEffect.equal_raw_weight_obstruction

#print axioms APFOne.FirstWriteEffect.prepared_controls
#print axioms APFOne.FirstWriteEffect.phase_table_preserves_ray
#print axioms APFOne.FirstWriteEffect.original_signs_to_pair_effect
#print axioms APFOne.FirstWriteEffect.full_task_threshold
