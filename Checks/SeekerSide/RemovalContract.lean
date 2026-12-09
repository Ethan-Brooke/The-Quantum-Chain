import RemotePreparation
import SignInputs

set_option autoImplicit false
set_option maxRecDepth 16000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.SignRequirement (bare keeper carried)

namespace APFOne.RemovalContract

/-- Failure is already in the first physical step and holds at any budget. -/
theorem bare_has_no_run (b : Bool) (y : St gTwo) :
    ¬ Executes step (writeServe site) (RemotePreparation.start b) y := by
  rintro ⟨_,⟨guard,_⟩,_⟩
  change gainPair false (RemotePreparation.field b site site) ≠ TwoWaysGrid.zeroJ at guard
  exact guard (by cases b <;> rfl)

theorem bare_unavailable (C : NNReal) (b : Bool) :
    ¬ InClass C gTwo (RemotePreparation.start b) bare.val := by
  rintro ⟨⟨y,ran⟩,_⟩
  exact bare_has_no_run b y ran

/-- The named original alignment, full joint membership, exact support,
exact three-address bill and a seeded run that actually serves every carried
task are compatible with failure on both remote-only preparations. -/
theorem full_service_counterexample (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    bare ∈ Retarget.joints C hr gTwo (carried C hr) ∧
    (∀ D : Dist gTwo, supportOf gTwo bare D = supportOf gTwo keeper D) ∧
    resource gTwo bare.val = resource gTwo keeper.val ∧
    calibration gTwo (resource gTwo bare.val) = 3 ∧
    (∀ b, InClass C gTwo (JointTicks.start b) bare.val ∧
      Executes step (writeServe site) (JointTicks.start b) (ServingMotion.finish (occTwo site)) ∧
      ∀ t ∈ carried C hr, t.val (APFB01.physicalClass (InClass C gTwo)
        (ServingMotion.finish (occTwo site))) = true) ∧
    ∀ b, ¬ InClass C gTwo (RemotePreparation.start b) bare.val := by
  have service := FirstPairRecord.complete_joint C hr site
  have price : calibration gTwo (resource gTwo bare.val) = 3 :=
    SignRequirement.bare_records ▸ ServingMotion.exact_bill site
  have all := SignRequirement.no_family_requires_rejection C hc hr (carried C hr) bare
    service.2 price.le service.2
  exact ⟨Set.mem_singleton _,service.2,service.1,SignRequirement.bare_records,
    price,all.2.2.2,bare_unavailable C⟩

/-- Instantiate the original B06 occupancy clause itself with this very
protocol and seeded input. The nonempty full family and original infimum
bound are retained. The later wording of B06 has its own source audit. -/
theorem original_occupancy_with_bare (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    APFB06.AmendedB06_20260914 (InClass C) (Retarget.domain C hr) protocols
      (Retarget.joints C hr) (fun g p => resource g p.val) calibration (cap C)
      (actualJointTwo C hr site) ∧ ∀ b, ¬ InClass C gTwo (RemotePreparation.start b) bare.val := by
  have full := (FirstPairRecord.complete_joint C hr site).2
  have admitted := (JointTicks.bare_serves_both C hc true).2.2
  let e := Retarget.tasks C hr gTwo
  have present : e.symm (dGridTwo site) ∈ carried C hr :=
    Finset.mem_map.mpr ⟨dGridTwo site,Finset.mem_insert_self ..,rfl⟩
  have cost : APFB06.originalCost (Retarget.joints C hr gTwo)
      (fun q : Pr gTwo => resource gTwo q.val) (calibration gTwo) (carried C hr)
      ≤ (calibration gTwo (resource gTwo bare.val) : ENNReal) :=
    sInf_le ⟨bare,full,rfl⟩
  have capBound : calibration gTwo (resource gTwo bare.val) ≤ cap C gTwo := admitted.2
  refine ⟨⟨⟨gTwo,alignTwo C hr site⟩,Set.mem_singleton _,⟨_,present⟩,
    cost.trans (by exact_mod_cast capBound),bare,full,JointTicks.start true,admitted⟩,
    bare_unavailable C⟩

/-- Choosing any further existing task family that a full original protocol
can afford does not enforce removal: the fixed bare protocol serves it too. -/
theorem no_serviceable_family_forces_removal (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (S : Finset (SignRequirement.Task C hr)) (p : Pr gTwo)
    (full : p ∈ Retarget.joints C hr gTwo (carried C hr))
    (price : calibration gTwo (resource gTwo p.val) ≤ 3)
    (extra : p ∈ Retarget.joints C hr gTwo S) :
    bare ∈ Retarget.joints C hr gTwo (carried C hr) ∧ bare ∈ Retarget.joints C hr gTwo S ∧
    resource gTwo bare.val = resource gTwo p.val ∧
    (∀ b, InClass C gTwo (JointTicks.start b) bare.val) ∧
    ∀ b, ¬ InClass C gTwo (RemotePreparation.start b) bare.val := by
  obtain ⟨a,d,records,ran⟩ := SignRequirement.no_family_requires_rejection C hc hr S p full price extra
  exact ⟨a,d,records,fun b => (ran b).1,bare_unavailable C⟩

/-- Removing the local singlet changes no presently listed reading. Even so,
the bare writer separates the two input continuation profiles. -/
theorem same_readings_different_futures (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    (∀ t : SignRequirement.Task C hr,
      t.val (APFB01.physicalClass (InClass C gTwo) (JointTicks.start b)) =
      t.val (APFB01.physicalClass (InClass C gTwo) (RemotePreparation.start b))) ∧
    InClass C gTwo (JointTicks.start b) ≠ InClass C gTwo (RemotePreparation.start b) := by
  constructor
  · intro t
    have same : SignInputs.listed (JointTicks.start b) = SignInputs.listed (RemotePreparation.start b) :=
      SignInputs.listed_of_books_and_marks rfl rfl
    exact congrFun same (Retarget.tasks C hr gTwo t)
  · intro eq
    have ad := (JointTicks.bare_serves_both C hc b).2.2
    exact bare_unavailable C b (eq ▸ ad)

#print axioms bare_has_no_run
#print axioms full_service_counterexample
#print axioms original_occupancy_with_bare
#print axioms no_serviceable_family_forces_removal
#print axioms same_readings_different_futures
end APFOne.RemovalContract
