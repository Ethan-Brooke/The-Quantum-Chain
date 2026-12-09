import CoherentCarrier
import Definitions.Def_APFSib_TheJointFragmentOfTheWorldOfTwoCarriersAndTwoHelpersTreesOnTheJointWithLeavesReadYesOrLabelledTheirMatricesAndTheWorldsWeight
import Definitions.Def_APFMark_TwoModulatorsReadAsTheNumberOfAPlaceOfTheGridWorld

set_option autoImplicit false

open APFMark.Inside
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TurnRule3 (weight)
open APFSib.JointBridge APFSib.JointFrag APFSib.Fragment

namespace APFOne.NativePreparation

/-- Embed the existing two-modulator reading on the first two carrier corners. -/
def carrierJoint (a b : APFMark.Inside.St modulator) : Joint2 :=
  (numOfTwo a b, ⟨0, 0, 0, 0⟩)

theorem carrier_weight (a b : APFMark.Inside.St modulator) : jweight (carrierJoint a b) = 4 := by
  have one (v : Bool) : signZ v ^ 2 = 1 := by cases v <;> norm_num [signZ]
  simp [jweight, carrierJoint, numOfTwo, weight, one]

/-- One joint with unit rational preparation weight. -/
def pureJoint (j : Joint2) (hj : jweight j ≠ 0) : JMix :=
  ⟨1, ⟨fun _ => (1, j), ⟨fun _ => ⟨by change (0 : ℚ) ≤ 1; norm_num, hj⟩, by simp⟩⟩⟩

def ofModulators (a b : APFMark.Inside.St modulator) : JMix :=
  pureJoint (carrierJoint a b) (by rw [carrier_weight]; decide)

/-- The result has exactly the preparation type consumed by Sib's joint fragment. -/
def atSituation {S : Type} {A : S → Type} (sem : ∀ s, A s → Inst S)
    (meets : S → S → Bool) (s₀ : Fin 4 → S) (a b : APFMark.Inside.St modulator) :
    (jointFragment sem meets s₀).St := ofModulators a b

theorem carrier_density (a b : APFMark.Inside.St modulator) (u v : Fin 2 × Fin 2) :
    rhoJ (ofModulators a b) (corners u) (corners v) =
      (1/4 : ℂ) * (APFSib.Place.toC (carrierJoint a b) u *
                    star (APFSib.Place.toC (carrierJoint a b) v)) := by
  unfold rhoJ ofModulators pureJoint
  rw [Fin.sum_univ_one]
  simp [carrier_weight, ketN, jvec]

/-- The real quadratic weight of the equal-sum carrier projector, from the native density. -/
noncomputable def equalSum (s : JMix) : ℝ :=
  let p := corners (0,0)
  let q := corners (0,1)
  ((rhoJ s p p + rhoJ s p q + rhoJ s q p + rhoJ s q q).re) / 2

theorem equalSum_from_corners (a b : APFMark.Inside.St modulator) :
    equalSum (ofModulators a b) =
      let j := carrierJoint a b
      let u := APFSib.Place.toC j (0,0)
      let v := APFSib.Place.toC j (0,1)
      Complex.normSq (u + v) / 8 := by
  unfold equalSum
  simp only [carrier_density]
  generalize APFSib.Place.toC (carrierJoint a b) (0,0) = u
  generalize APFSib.Place.toC (carrierJoint a b) (0,1) = v
  simp [Complex.normSq_apply, Complex.mul_re, Complex.add_re, Complex.add_im,
        Complex.conj_re, Complex.conj_im]
  ring

open APFPaper1.Continuation APFOne.TurnWriter

/-- The existing B06 word's two modulators as an input to Sib's native fragment. -/
def original (x : APFOne.St gTwo) : JMix := ofModulators (firstOf x.2) (secondOf x.2)

theorem original_response (x : APFOne.St gTwo) :
    equalSum (original x) = APFSib.Place.stateAt (APFSib.Place.toC (SibCoherentCarrier.joint x))
      SibCoherentCarrier.plus := by
  rw [SibCoherentCarrier.equal_sum_on_every_input, original, equalSum_from_corners]
  change Complex.normSq (APFSib.Place.toC (SibCoherentCarrier.joint x) (0,0) +
                         APFSib.Place.toC (SibCoherentCarrier.joint x) (0,1)) / 8 = _
  rw [SibCoherentCarrier.carrier_on_the_original]
  simp [SibCoherentCarrier.vector, Sib263Comparison.equalSumWeight, Complex.normSq_apply]
  ring

theorem native_responses :
    equalSum (original (SibCoherentCarrier.control false)) = 1 ∧
    equalSum (original (SibCoherentCarrier.control true)) = 1/2 := by
  simp only [original_response]
  exact SibCoherentCarrier.responses

end APFOne.NativePreparation

#print axioms APFOne.NativePreparation.carrier_weight
#print axioms APFOne.NativePreparation.carrier_density
#print axioms APFOne.NativePreparation.equalSum_from_corners

#print axioms APFOne.NativePreparation.original_response
#print axioms APFOne.NativePreparation.native_responses
