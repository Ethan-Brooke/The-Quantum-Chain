import GuardTransfer
import RelativeStageCheck

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFMark.Inside LawsOfForm
open APFOne.TurnWriter APFOne.OccupiedFlight APFOne.RelativeRead
open APFOne.RelativeRecombination APFOne.Sib263Comparison
open APFOne.TicksBeforePair (site)

namespace APFOne.OriginalEqualSum

-- Both imported comparisons use these original blank-record preparations.
private def signMarks (turned : Bool) : APFMark.Words.St twoModulators :=
  (fun _ => LawsOfForm.Form.blank, fun j =>
    if j.val = 0 ∨ j.val = 9 ∨ (turned = true ∧ j.val = 13)
    then LawsOfForm.marked else LawsOfForm.Form.blank)

def start (turned : Bool) : St gTwo := FirstPairRecord.start site false (signMarks turned)
def firstCut (turned : Bool) : St gTwo := FirstPairRecord.target site (signMarks turned)

/-- Give the readout the entire post-write grid (including the grid amplitudes)
and both listed mark readings. The hidden modulator state is outside this interface. -/
def firstView (turned : Bool) : TiedGrid.St × Outputs :=
  ((firstCut turned).1, reported (firstCut turned))

noncomputable def wanted (turned : Bool) : ℝ := equalSumWeight (represented (start turned))

theorem views_agree : firstView false = firstView true := by
  obtain ⟨grid, records⟩ := CircleGuardTransfer.identical_first_record
  exact Prod.ext grid (congrArg (fun t : (TiedGrid.Rc → Bool) × Outputs => t.2) records)

theorem target_weights : wanted false = 1 ∧ wanted true = 1/2 :=
  equal_sum_on_the_two_controls

/-- A fixed rule on the available record may return any real answer weight,
including the probability of label zero under a fixed randomized postprocessing rule. -/
theorem worst_error_ge_quarter (w : TiedGrid.St × Outputs → ℝ) :
    1/4 ≤ max |w (firstView false) - wanted false| |w (firstView true) - wanted true| := by
  rw [target_weights.1, target_weights.2, views_agree]
  let x := w (firstView true)
  change 1/4 ≤ max |x - 1| |x - 1/2|
  linarith [neg_le_abs (x - 1), le_abs_self (x - 1/2),
    le_max_left |x - 1| |x - 1/2|, le_max_right |x - 1| |x - 1/2|]

theorem midpoint_attains_bound :
    max |3/4 - wanted false| |3/4 - wanted true| = 1/4 := by
  rw [target_weights.1, target_weights.2]
  norm_num

/-- Any transfer based on the first view, even into an unrestricted intermediate
state space, has the same lower bound when followed by a fixed carrier readout. -/
theorem no_record_factored_handoff {Carrier : Type*}
    (send : TiedGrid.St × Outputs → Carrier) (readWeight : Carrier → ℝ)
    {δ : ℝ} (tight : δ < 1/4) :
    ¬ ∀ b : Bool, |readWeight (send (firstView b)) - wanted b| ≤ δ := by
  intro h
  exact (not_le_of_gt tight)
    ((worst_error_ge_quarter (fun v => readWeight (send v))).trans
      (max_le (h false) (h true)))

/-- Both runs retain the literal writer-plus-keeper word, its full served family,
its support for every distinction, and its exact resource set and calibration.
The bound applies jointly to the first recorded observations of those same runs. -/
theorem same_full_service_and_first_record_bound (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    (∀ b : Bool,
      let a := start b
      let cut := firstCut b
      let w := FirstPairRecord.fullProtocol site
      let y := ServingMotion.finish cut
      (∀ r, a.1.1 r = false) ∧ reported a = (false,false) ∧
      w.val.2 = Word.cons (writer site) (pKeepTwo site).val.2 ∧
      step gTwo gTwo (writer site) a cut ∧ cut.1.1 (pairKey site) = true ∧
      reported cut = (false,false) ∧
      w ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
      Executes step w.val.2 a y ∧ InClass C gTwo a w.val ∧
      (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo) y) = true) ∧
      (∀ D : Dist gTwo, supportOf gTwo w D = supportOf gTwo (pKeepTwo site) D) ∧
      resource gTwo w.val = resource gTwo (pKeepTwo site).val ∧
      calibration gTwo (resource gTwo w.val) = 3) ∧
    ∀ score : TiedGrid.St × Outputs → ℝ,
      1/4 ≤ max |score (firstView false) - wanted false| |score (firstView true) - wanted true| :=
  ⟨fun b => CircleGuardTransfer.same_server C hc hr b, worst_error_ge_quarter⟩

#print axioms views_agree
#print axioms target_weights
#print axioms worst_error_ge_quarter
#print axioms midpoint_attains_bound
#print axioms no_record_factored_handoff
#print axioms same_full_service_and_first_record_bound
end APFOne.OriginalEqualSum
