import NativePreparation
import StageParameters
import HandoffExecution
import OriginalFirstRecord

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFMark.Inside
open APFOne.OriginalEqualSum APFOne.RelativeRead APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)

namespace APFOne.SibHandoffResult

noncomputable def nativeWeight (x : St gTwo) : ℝ :=
  NativePreparation.equalSum (NativePreparation.original x)

theorem native_response_on_original (b : Bool) : nativeWeight (start b) = wanted b := by
  exact (NativePreparation.original_response (start b)).trans
    (SibCoherentCarrier.equal_sum_on_every_input (start b))

/-- The physical wider reporter provides an exact statistic for the native
carrier density on every possible state of the two-modulator context. -/
theorem wider_report_statistic (x : St gTwo) :
    HandoffExecution.weightFromBits (reported (report x)) = nativeWeight x := by
  exact (HandoffExecution.reported_weight_on_all_inputs x).trans
    ((NativePreparation.original_response x).trans
      (SibCoherentCarrier.equal_sum_on_every_input x)).symm

/-- Even a different encoding in the grid is insufficient if it has to
preserve these weights on both successful executions of one joined word. -/
theorem no_weight_faithful_grid_handoff {h : Ctx} (w : Word Fr gTwo h)
    (decode : TiedGrid.St → APFSib.JointBridge.JMix) {δ : ℝ} (tight : δ < 1/4) :
    ¬ ∃ ends : Bool → St h, ∀ b, Executes step w (start b) (ends b) ∧
      |NativePreparation.equalSum (decode (ends b).1) - nativeWeight (start b)| ≤ δ := by
  rintro ⟨ends,ran⟩
  have same := ResponseDependence.same_grid_after_response w
    (show (start false).1 = (start true).1 from rfl) (ran false).1 (ran true).1
  have left := (ran false).2
  have right := (ran true).2
  rw [← same] at right
  rw [native_response_on_original, target_weights.1] at left
  rw [native_response_on_original, target_weights.2] at right
  have lo := (abs_le.mp left).1
  have hi := (abs_le.mp right).2
  linarith

/-- The identical original serving process and its first actual record,
with the impossibility measured against the native Sib density on those starts. -/
theorem original_first_record (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    (∀ b : Bool,
      let w := FirstPairRecord.fullProtocol site
      let x := start b
      let cut := firstCut b
      let y := ServingMotion.finish cut
      (∀ r, x.1.1 r = false) ∧ reported x = (false,false) ∧
      w.val.2 = Word.cons (writer site) (pKeepTwo site).val.2 ∧
      step gTwo gTwo (writer site) x cut ∧ cut.1.1 (pairKey site) = true ∧
      reported cut = (false,false) ∧
      w ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
      Executes step w.val.2 x y ∧ InClass C gTwo x w.val ∧
      (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo) y) = true) ∧
      (∀ D : Dist gTwo, supportOf gTwo w D = supportOf gTwo (pKeepTwo site) D) ∧
      resource gTwo w.val = resource gTwo (pKeepTwo site).val ∧
      calibration gTwo (resource gTwo w.val) = 3) ∧
    firstView false = firstView true ∧
    nativeWeight (start false) = 1 ∧ nativeWeight (start true) = 1/2 ∧
    ∀ score : TiedGrid.St × Outputs → ℝ,
      1/4 ≤ max |score (firstView false) - nativeWeight (start false)|
                 |score (firstView true) - nativeWeight (start true)| := by
  obtain ⟨served,bound⟩ := same_full_service_and_first_record_bound C hc hr
  simpa only [native_response_on_original] using
    And.intro served (And.intro views_agree (And.intro target_weights.1 (And.intro target_weights.2 bound)))

end APFOne.SibHandoffResult

#print axioms APFOne.SibHandoffResult.native_response_on_original
#print axioms APFOne.SibHandoffResult.wider_report_statistic
#print axioms APFOne.SibHandoffResult.no_weight_faithful_grid_handoff
#print axioms APFOne.SibHandoffResult.original_first_record
