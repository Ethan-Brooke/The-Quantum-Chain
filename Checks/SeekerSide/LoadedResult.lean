import LoadedPreparation
import IndependentPackets
import LocalInlet
import ScaledService
import FirstWriteEffect
import LoadedRecordBill

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside APFOne.TurnWriter APFOne.OccupiedFlight APFOne.RelativeRead
open APFOne.TicksBeforePair (site)

namespace APFOne.LoadedResult

abbrev ctrl := SibCoherentCarrier.control

def scale (b : Bool) : ℤ × ℤ := if b then (0,2) else (2,2)
def sourceField (b : Bool) := IndependentInlet.packet (ctrl b)
def arrival (b : Bool) := LoadedInlet.blank (ctrl b).2 (LoadedInlet.fly (sourceField b))
def target (b : Bool) := FirstPairRecord.target site (ctrl b).2
def scaledCut (b : Bool) := CornerScalar.state (scale b) (target b)

/-- Two independent packets deliver the coherent sum at the opposed writer.
The scale reflects the raw integral amplitude of the arriving field. -/
theorem independent_gain (b : Bool) :
    gainPair false ((arrival b).1.2 site site) = CornerScalar.joint (scale b) TwoWays.singlet := by
  let a := IndependentInlet.amplitude (firstOf (ctrl b).2)
  let c := IndependentInlet.amplitude (secondOf (ctrl b).2)
  change gainPair false (LoadedInlet.fly (IndependentInlet.emit a c) site site) = _
  rw [(IndependentInlet.transport a c).2, (IndependentInlet.analysed_by_flight a c).1]
  cases b <;> rfl

private theorem nonzero (b : Bool) : scale b ≠ (0,0) := by cases b <;> decide +kernel

/-- Separately supplied source packets; three installed empty-charge ticks;
then the literal original writer and keeper. Full joint membership and the
exact bill are checked also for the composite word including the ticks. -/
theorem independent_source_and_full_service (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let pre := LoadedInlet.blank (ctrl b).2 (sourceField b)
    let y := ServingMotion.finish (scaledCut b)
    let w := FirstPairRecord.fullProtocol site
    let whole := LoadedInlet.preparedServer
    (pre.1.2 site site = zeroJ) ∧ charge SourceHandoff.ingress = ∅ ∧
    Executes step SourceHandoff.ingress pre (arrival b) ∧ (∀ r, (arrival b).1.1 r = false) ∧
    IndependentInlet.fraction ((arrival b).1.2 site site) = (if b then (1/2 : ℝ) else 1) ∧
    gainPair false ((arrival b).1.2 site site) = CornerScalar.joint (scale b) TwoWays.singlet ∧
    w.val.2 = Word.cons (writer site) (pKeepTwo site).val.2 ∧
    step gTwo gTwo (writer site) (arrival b) (scaledCut b) ∧ (scaledCut b).1.1 (pairKey site) = true ∧
    scaledCut b ≠ target b ∧
    APFB01.physicalClass (InClass C gTwo) (scaledCut b) = APFB01.physicalClass (InClass C gTwo) (target b) ∧
    APFB01.physicalClass (InClass C gTwo) y =
      APFB01.physicalClass (InClass C gTwo) (ServingMotion.finish (target b)) ∧
    w ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step w.val.2 (arrival b) y ∧ InClass C gTwo (arrival b) w.val ∧
    (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo) y) = true) ∧
    whole.val.2 = SourceHandoff.ingress.append w.val.2 ∧
    Executes step whole.val.2 pre y ∧ InClass C gTwo pre whole.val ∧
    (∀ D : Dist gTwo, supportOf gTwo whole D = supportOf gTwo (pKeepTwo site) D) ∧
    whole ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    resource gTwo whole.val = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (resource gTwo whole.val) = 3 := by
  dsimp only
  obtain ⟨empty,word,first,paid,_,classCut,classEnd,member,exec,admit,served,_,_,_⟩ :=
    ScaledService.service_from_scaled_filter C hc hr site (LoadedInlet.fly (sourceField b))
      (scale b) (nonzero b) (independent_gain b) (ctrl b).2
  have inb := IndependentInlet.actual_flight (ctrl b)
  have fraction := IndependentInlet.local_response (ctrl b)
  have wt : NativePreparation.equalSum (NativePreparation.original (ctrl b)) =
      (if b then (1/2 : ℝ) else 1) := by
    cases b <;> first | exact NativePreparation.native_responses.1 | exact NativePreparation.native_responses.2
  have raw : scaledCut b ≠ target b := by
    intro eq
    have hs := (ScaledService.exact_raw_target_iff (scale b) site (ctrl b).2).mp eq
    cases b <;> norm_num [scale] at hs
  have whole : Executes step LoadedInlet.preparedServer.val.2
      (LoadedInlet.blank (ctrl b).2 (sourceField b)) (ServingMotion.finish (scaledCut b)) :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,exec⟩
  have price := (ServingMotion.admitted_from_start C hc site Finset.univ).2
  obtain ⟨supp,mem⟩ := LoadedInlet.full_joint C hr
  exact ⟨(IndependentInlet.transport _ _).1,inb.2,inb.1,empty,fraction.trans wt,independent_gain b,
    word,first,paid,raw,classCut,classEnd,member,exec,admit,served,rfl,whole,
    ⟨⟨_,whole⟩, LoadedInlet.bill ▸ price⟩,supp,mem,LoadedInlet.bill,LoadedInlet.bill ▸ ServingMotion.exact_bill site⟩

/-- The upstream ray representative is jointly prepared first. The same ticks
deliver it locally; the original writer now produces the literal singlet. -/
theorem representative_source_and_full_service (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let j := FirstWriteEffect.phasePreparation (ctrl b)
    let pre := LoadedInlet.blank (ctrl b).2 (LoadedInlet.source j)
    let localStart := LoadedInlet.blank (ctrl b).2 (LoadedInlet.fly (LoadedInlet.source j))
    let y := ServingMotion.finish (target b)
    let w := FirstPairRecord.fullProtocol site
    let whole := LoadedInlet.preparedServer
    pre.1.2 site site = zeroJ ∧ charge SourceHandoff.ingress = ∅ ∧
    Executes step SourceHandoff.ingress pre localStart ∧ (∀ r, localStart.1.1 r = false) ∧ localStart.1.2 site site = j ∧
    APFSib.Place.stateAt (APFSib.Place.toC j) (APFSib.Place.pairM false) = (if b then (1/2:ℝ) else 1) ∧
    gainPair false j = TwoWays.singlet ∧ step gTwo gTwo (writer site) localStart (target b) ∧
    Executes step w.val.2 localStart y ∧ InClass C gTwo localStart w.val ∧
    whole.val.2 = SourceHandoff.ingress.append w.val.2 ∧ Executes step whole.val.2 pre y ∧
    InClass C gTwo pre whole.val ∧
    (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo) y) = true) ∧
    (∀ D : Dist gTwo, supportOf gTwo whole D = supportOf gTwo (pKeepTwo site) D) ∧
    whole ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    resource gTwo whole.val = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (resource gTwo whole.val) = 3 := by
  dsimp only
  rw [FirstWriteEffect.prepared_controls]
  have gain := FirstWriteEffect.gain_loaded b
  obtain ⟨ticks,blank,arrived,first,exec,admit,whole,wholeAdmit,served,supp,member,bill,price⟩ :=
    LoadedInlet.delivered_and_served C hc hr (FirstWriteEffect.loaded b) gain (ctrl b).2
  exact ⟨(LoadedInlet.exact_local_delivery _).1,SourceHandoff.free,ticks,blank,arrived,
    FirstWriteEffect.ratios b,gain,first,exec,admit,rfl,whole,wholeAdmit,served,supp,member,bill,price⟩

/-- Even the distinct raw Gaussian scales produce one registered output on
the two successful opposed writes. The complementary write has a fourth
address when followed by the keeper, which then requires the absent opposed key. -/
theorem first_record_and_other_outcome :
    ((scaledCut false).1.1 = (scaledCut true).1.1 ∧
      ∀ d : Dist gTwo, d.val (scaledCut false) = d.val (scaledCut true)) ∧
    ((target false).1.1 = (target true).1.1 ∧
      ∀ d : Dist gTwo, d.val (target false) = d.val (target true)) ∧
    (∀ x y : St gTwo, x.1.1 (pairKey site) = false →
      ¬ Executes step (Word.cons (LoadedRecordBill.otherWriter site) (pKeepTwo site).val.2) x y) ∧
    calibration gTwo (resource gTwo ⟨(pKeepTwo site).val.1,
      Word.cons (LoadedRecordBill.otherWriter site) (pKeepTwo site).val.2⟩) = 4 := by
  have vf (b : Bool) := ScaledService.writes_from_field site (LoadedInlet.fly (sourceField b))
    (scale b) (nonzero b) (independent_gain b) (ctrl b).2
  obtain ⟨_,_,_,books,_,ds⟩ := LoadedRecordBill.same_first_registered site
    (show (arrival false).1.1 = (arrival true).1.1 from rfl)
    (show reported (arrival false) = reported (arrival true) from rfl) rfl (vf false) (vf true)
  have rg (b : Bool) := LoadedPreparation.writes_from_joint site (FirstWriteEffect.loaded b)
    (FirstWriteEffect.gain_loaded b) (ctrl b).2
  obtain ⟨_,_,_,booksR,_,dsR⟩ := LoadedRecordBill.same_first_registered site
    (x := LoadedPreparation.start site (FirstWriteEffect.loaded false) (ctrl false).2)
    (y := LoadedPreparation.start site (FirstWriteEffect.loaded true) (ctrl true).2)
    (a := target false) (b := target true) rfl rfl rfl (rg false) (rg true)
  exact ⟨⟨books,ds⟩,⟨booksR,dsR⟩,LoadedRecordBill.other_then_keeper_fails site,
    LoadedRecordBill.other_then_keeper_costs_four site⟩

end APFOne.LoadedResult
#print axioms APFOne.LoadedResult.independent_gain
#print axioms APFOne.LoadedResult.independent_source_and_full_service
#print axioms APFOne.LoadedResult.representative_source_and_full_service
#print axioms APFOne.LoadedResult.first_record_and_other_outcome
