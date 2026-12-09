import SibHandoffResult

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside LawsOfForm APFOne.TurnWriter APFOne.OccupiedFlight APFOne.RelativeRead
open APFOne.TicksBeforePair (site)
open APFSib.Place Matrix

namespace APFOne.LoadedPreparation

/-- The grid is physically initialized with the supplied joint at the writer's
site. All grid records are initially blank. -/
def start (p : V3) (j : TwoWays.Joint2) (marks : APFMark.Words.St twoModulators) : St gTwo :=
  ((fun _ => false, onlyAtJ p p j), marks)

theorem writes_from_joint (p : V3) (j : TwoWays.Joint2) (kept : gainPair false j = TwoWays.singlet)
    (marks : APFMark.Words.St twoModulators) :
    step gTwo gTwo (writer p) (start p j marks) (FirstPairRecord.target p marks) := by
  constructor
  · change pairOpen false (onlyAtJ p p j p p)
    simp only [onlyAtJ,true_and,if_true,pairOpen,kept]
    decide
  · symm
    refine Prod.ext ?_ rfl
    apply Prod.ext
    · change Function.update (fun _ => false) (pairKey p) true = fun r => decide (r = pairKey p)
      funext r
      by_cases h : r = pairKey p
      · subst r; simp
      · simp [h]
    · change madePairF p false (onlyAtJ p p j) = tiedAt p
      simp [madePairF,onlyAtJ,tiedAt,kept]

/-- Every input joint in the exact filter fibre can feed the same original
writer and keeper. The complete carried task, all supports and the exact bill
are asserted on these actual runs. -/
theorem service_from_joint (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (p : V3) (j : TwoWays.Joint2) (kept : gainPair false j = TwoWays.singlet)
    (marks : APFMark.Words.St twoModulators) :
    let a := start p j marks
    let x := FirstPairRecord.target p marks
    let y := ServingMotion.finish x
    let w := FirstPairRecord.fullProtocol p
    (∀ r, a.1.1 r = false) ∧ w.val.2 = Word.cons (writer p) (pKeepTwo p).val.2 ∧
    step gTwo gTwo (writer p) a x ∧ x.1.1 (pairKey p) = true ∧ x.2 = marks ∧
    w ∈ Retarget.joints C hr gTwo (alignTwo C hr p).carried ∧
    Executes step w.val.2 a y ∧ InClass C gTwo a w.val ∧
    (∀ t ∈ (alignTwo C hr p).carried, t.val (APFB01.physicalClass (InClass C gTwo) y) = true) ∧
    (∀ D : Dist gTwo, supportOf gTwo w D = supportOf gTwo (pKeepTwo p) D) ∧
    resource gTwo w.val = resource gTwo (pKeepTwo p).val ∧ calibration gTwo (resource gTwo w.val) = 3 := by
  dsimp only
  have first := writes_from_joint p j kept marks
  obtain ⟨_,paid,_,_,_,tail,_,_,_,served,bill,price⟩ :=
    FirstPairRecord.first_writer_full_service C hc hr p false marks
  have full : Executes step (writeServe p) (start p j marks)
      (ServingMotion.finish (FirstPairRecord.target p marks)) := ⟨_,first,tail⟩
  obtain ⟨support,member⟩ := FirstPairRecord.complete_joint C hr p
  exact ⟨fun _ => rfl,rfl,first,paid,rfl,member,full,
    ⟨⟨_,full⟩, bill ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩,
    served,support,bill,price⟩

/-- A second coherent choice of basis. For amplitudes A and B, it uses
(cB,cA,-cA,-cB), where c=(1-i)/2. For the original sign points the real
and imaginary parts of cA and cB are integers. -/
def splitBasis (n : Num4) : TwoWays.Joint2 :=
  let ar := (n.r + n.x) / 2
  let ai := (n.x - n.r) / 2
  let br := (n.y + n.z) / 2
  let bi := (n.z - n.y) / 2
  (⟨br,bi,ar,ai⟩, ⟨-ar,-ai,-br,-bi⟩)

def controlJoint (b : Bool) := splitBasis (HandoffExecution.sourceNumber (OriginalEqualSum.start b))

theorem control_joint_values :
    controlJoint false = (⟨1,0,1,0⟩,⟨-1,0,-1,0⟩) ∧
    controlJoint true = (⟨0,1,1,0⟩,⟨-1,0,0,-1⟩) := ⟨rfl,rfl⟩

theorem loaded_at_site (b : Bool) :
    let s := start site (controlJoint b) (OriginalEqualSum.start b).2
    s.1.2 site site = splitBasis (HandoffExecution.sourceNumber s) := by
  change onlyAtJ site site (controlJoint b) site site = controlJoint b
  simp [onlyAtJ]

theorem control_filter (b : Bool) : gainPair false (controlJoint b) = TwoWays.singlet := by
  cases b <;> rfl

theorem control_distinct : controlJoint false ≠ controlJoint true := by
  rw [control_joint_values.1,control_joint_values.2]
  decide

/-- In this basis the squared norm on the selected side is half the
incident norm on both controls even though the relative phase differs. -/
theorem constant_filter_fraction (b : Bool) :
    (APFSib.JointBridge.jweight (gainPair false (controlJoint b)) : ℝ) /
      APFSib.JointBridge.jweight (controlJoint b) = 1/2 := by
  rw [control_filter]
  cases b <;> norm_num [control_joint_values, APFSib.JointBridge.jweight,
    APFPaper6.TurnRule3.weight,TwoWays.singlet]

noncomputable def c : ℂ := ⟨1/2,-1/2⟩

/-- The cost of the linear four-corner encoding equals the input norm. -/
theorem split_isometry (a b : ℂ) :
    Complex.normSq (c*b) + Complex.normSq (c*a) +
      Complex.normSq (-(c*a)) + Complex.normSq (-(c*b)) =
        Complex.normSq a + Complex.normSq b := by
  simp only [Complex.normSq_neg,Complex.normSq_mul]
  norm_num [c, Complex.normSq_apply]
  ring

/-- The normalized equal-sum direction becomes (1,1,-1,-1)/2.
This is its physical carrier quadratic response on this grid joint. -/
noncomputable def equalSumOnGrid (j : TwoWays.Joint2) : ℝ :=
  let v := toC j
  Complex.normSq (v (0,0) + v (0,1) - v (1,0) - v (1,1)) /
    (4 * APFSib.JointBridge.jweight j)

/-- The native matrix of the projector onto the transported equal-sum direction. -/
noncomputable def gridPlus : Matrix Ix Ix ℂ := fun i j => if i.1 = j.1 then 1/4 else -1/4

private theorem numerator (v : Ix → ℂ) :
    wform v (gridPlus *ᵥ v) =
      Complex.normSq (v (0,0) + v (0,1) - v (1,0) - v (1,1)) / 4 := by
  norm_num [wform, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    gridPlus, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.inv_re,
    Complex.inv_im, Complex.normSq_apply, Complex.star_def]
  ring

private theorem denominator (j : TwoWays.Joint2) :
    wform (toC j) (toC j) = (APFSib.JointBridge.jweight j : ℝ) := by
  norm_num [wform,toC,cpart,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,
    APFSib.JointBridge.jweight,weight,Complex.mul_re, Complex.star_def]
  ring

theorem actual_grid_response (j : TwoWays.Joint2) :
    stateAt (toC j) gridPlus = equalSumOnGrid j := by
  rw [stateAt,numerator,denominator,div_div]
  rfl

private theorem sign_points (a b c d : Bool) :
    equalSumOnGrid (splitBasis ⟨signZ a,signZ b,signZ c,signZ d⟩) =
    Sib263Comparison.equalSumWeight ⟨signOf a,signOf b,signOf c,signOf d⟩ := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [splitBasis, equalSumOnGrid, toC, cpart, APFSib.JointBridge.jweight, weight,
      signZ, signOf,Sib263Comparison.equalSumWeight, Complex.normSq_apply]

/-- On all sixteen sign points the transported native matrix has exactly the
earlier equal-sum weight. Its incident amplitudes occupy the actual grid. -/
theorem transported_on_every_input (s : St gTwo) :
    stateAt (toC (splitBasis (HandoffExecution.sourceNumber s))) gridPlus =
      SibHandoffResult.nativeWeight s := by
  rw [actual_grid_response,SibHandoffResult.nativeWeight,NativePreparation.original_response,
    SibCoherentCarrier.equal_sum_on_every_input]
  exact sign_points ((readsCell (firstOf s.2)).2 3) ((readsCell (firstOf s.2)).2 7)
    ((readsCell (secondOf s.2)).2 3) ((readsCell (secondOf s.2)).2 7)

theorem grid_responses :
    equalSumOnGrid (controlJoint false) = 1 ∧ equalSumOnGrid (controlJoint true) = 1/2 := by
  rw [control_joint_values.1,control_joint_values.2]
  norm_num [equalSumOnGrid,toC,APFSib.Place.cpart,APFSib.JointBridge.jweight,
    APFPaper6.TurnRule3.weight, Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]

theorem controlled_write (b : Bool) :
    let x := start site (controlJoint b) (OriginalEqualSum.start b).2
    step gTwo gTwo (writer site) x (OriginalEqualSum.firstCut b) :=
  writes_from_joint site _ (control_filter b) _

end APFOne.LoadedPreparation

#print axioms APFOne.LoadedPreparation.writes_from_joint
#print axioms APFOne.LoadedPreparation.service_from_joint
#print axioms APFOne.LoadedPreparation.loaded_at_site
#print axioms APFOne.LoadedPreparation.control_filter
#print axioms APFOne.LoadedPreparation.constant_filter_fraction
#print axioms APFOne.LoadedPreparation.split_isometry
#print axioms APFOne.LoadedPreparation.actual_grid_response
#print axioms APFOne.LoadedPreparation.transported_on_every_input
#print axioms APFOne.LoadedPreparation.grid_responses
#print axioms APFOne.LoadedPreparation.controlled_write
