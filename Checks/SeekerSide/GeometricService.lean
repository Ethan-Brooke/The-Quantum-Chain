import GeometricPackets
import RouteService
import RawWriteScore

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight APFOne.RelativeRead
open APFOne.TicksBeforePair (site)

namespace APFOne.GeometricService

abbrev source := GeometricPackets.source (1,1) (1,1)

theorem reaches_original_joints : RouteService.Lands source := by
  intro i
  cases i with
  | false => exact GeometricPackets.original_local_joint false
  | true => exact GeometricPackets.original_local_joint true

/-- One unchanged raw start and two independent choices before the first write.
Every branch executes at the literal original server, with exactly its bill. -/
theorem operational_history (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (route setting : Bool) :
    let start := RouteService.start source
    let arrival := RouteService.arrival source route setting
    let cut := RouteService.cut route setting
    let finish := ServingMotion.finish cut
    let server := FirstPairRecord.fullProtocol site
    let history := RouteService.history route setting
    start.1.2 site site = zeroJ ∧ (∀ r, arrival.1.1 r = false) ∧
    charge (RouteService.preparation route setting) = ∅ ∧
    InClass C gTwo start ⟨gTwo,RouteService.preparation route setting⟩ ∧
    server.val.2 = Word.cons (writer site) (pKeepTwo site).val.2 ∧
    step gTwo gTwo (writer site) arrival cut ∧ cut.1.1 (pairKey site) = true ∧
    APFB01.physicalClass (InClass C gTwo) finish =
      APFB01.physicalClass (InClass C gTwo) (ServingMotion.finish (LoadedResult.target setting)) ∧
    Executes step server.val.2 arrival finish ∧ InClass C gTwo arrival server.val ∧
    server ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo) finish) = true) ∧
    Executes step history start finish ∧ InClass C gTwo start ⟨gTwo,history⟩ ∧
    resource gTwo ⟨gTwo,history⟩ = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,history⟩) = 3 := by
  dsimp only
  obtain ⟨word,write,bit,_,cls,server,admit,task,_,joint,exec,whole,bill,price⟩ :=
    RouteService.full_service C hc hr source reaches_original_joints route setting
  exact ⟨GeometricPackets.site_empty (1,1) (1,1),fun _ => rfl,RouteService.free route setting,
    RouteService.admitted_preparation C source route setting,word,write,bit,cls,server,admit,joint,task,exec,whole,bill,price⟩

/-- The field actually surviving the original first write has the calibrated
score of the route for either mark setting. -/
theorem first_write_score (C : NNReal) (i j : Bool) :
    RawWriteScore.score (RouteService.cut i j) = RouteService.score i := by
  have h := RawWriteScore.same_physical_class_different_scores C (LoadedResult.ctrl j).2
  cases i
  · exact h.2.2.2.1
  · exact h.2.2.2.2

/-- The four different earlier choices produce one registered answer at the
first write, including every registered mark and grid distinction. -/
theorem same_first_answer (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i j : Bool) :
    (RouteService.cut i j).1.1 = (RouteService.cut false false).1.1 ∧
    ∀ d : Dist gTwo, d.val (RouteService.cut i j) = d.val (RouteService.cut false false) :=
  RouteService.same_first_registered C hc hr source reaches_original_joints i j false false

/-- A source restricted to some of these native histories is faithful on
every allowed trial exactly when its histories link the setting and route. -/
theorem faithful_trials_iff (allowed : Bool → Bool → Prop) :
    (∀ i j, allowed i j → IndependentInlet.fraction ((RouteService.arrival source i j).1.2 site site) =
      NativePreparation.equalSum (NativePreparation.original (RouteService.arrival source i j))) ↔
    ∀ i j, allowed i j → i = j := by
  constructor
  · intro h i j allow
    exact (RouteService.scores_agree_iff source reaches_original_joints i j).mp (h i j allow)
  · intro h i j allow
    exact (RouteService.scores_agree_iff source reaches_original_joints i j).mpr (h i j allow)

end APFOne.GeometricService
#print axioms APFOne.GeometricService.reaches_original_joints
#print axioms APFOne.GeometricService.operational_history
#print axioms APFOne.GeometricService.first_write_score
#print axioms APFOne.GeometricService.same_first_answer
#print axioms APFOne.GeometricService.faithful_trials_iff
