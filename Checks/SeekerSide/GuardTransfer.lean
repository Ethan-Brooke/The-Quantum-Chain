import OtherTaskProbe
import Theorems.Thm_APFB06_circle_world

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFMark.Inside LawsOfForm
open APFOne.TurnWriter APFOne.OccupiedFlight APFOne.RelativeRead
open APFOne.TicksBeforePair (site)

namespace APFOne.CircleGuardTransfer

-- The replay verifies both definitions against the earlier concrete controls.
private def signMarks (turned : Bool) : APFMark.Words.St twoModulators :=
  (fun _ => LawsOfForm.Form.blank, fun j =>
    if j.val = 0 ∨ j.val = 9 ∨ (turned = true ∧ j.val = 13)
    then LawsOfForm.marked else LawsOfForm.Form.blank)

private def signStart (turned : Bool) : St gTwo :=
  FirstPairRecord.start site false (signMarks turned)

/-- The two sources order their bits oppositely. -/
def circlePlace (v : Outputs) : APFB06.CircleWorld.Pl := (v.2,v.1)

def signedVector (v : Outputs) : ℝ × ℝ × ℝ × ℝ := (signOf v.1,signOf v.2,0,0)

theorem same_quarter (v : Outputs) :
    circlePlace (RelativeRead.quarter v) = APFB06.CircleWorld.turnP (circlePlace v) ∧
    signedVector (RelativeRead.quarter v) = APFPaper5.K3.coordQuarter (signedVector v) := by
  refine ⟨rfl,?_⟩
  rcases v with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [RelativeRead.quarter,signedVector,signOf,APFPaper5.K3.coordQuarter]

def guardAt (x : St gTwo) := APFB06.CircleWorld.openA (circlePlace (outs (secondOf x.2)))

private def firstCut (turned : Bool) := FirstPairRecord.target site (signMarks turned)

/-- The entire grid record book and the two registered mark readings. -/
def recorded (x : St gTwo) := (x.1.1,reported x)

theorem guard_on_controls (turned : Bool) :
    circlePlace (outs (secondOf (signStart turned).2)) =
      (if turned then APFB06.CircleWorld.xm else APFB06.CircleWorld.zm) ∧
    guardAt (signStart turned) = turned ∧ guardAt (firstCut turned) = turned ∧
    !(reported (report (signStart turned))).1 = guardAt (signStart turned) := by
  cases turned <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- A fixed original server whose very first fragment is already the first
    positive pair record. Both controls satisfy the entire initial/final
    service conditions, with the keeper's exact support and resources. -/
theorem same_server (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (turned : Bool) :
    let a := signStart turned
    let cut := firstCut turned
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
    calibration gTwo (resource gTwo w.val) = 3 := by
  obtain ⟨blank,paid,first,_,_,_,_,whole,adm,served,bill,price⟩ :=
    FirstPairRecord.first_writer_full_service C hc hr site false (signMarks turned)
  obtain ⟨support,member⟩ := FirstPairRecord.complete_joint C hr site
  have marks : reported (signStart turned) = (false,false) := by cases turned <;> rfl
  exact ⟨blank,marks,rfl,first,paid,marks,member,whole,adm,served,support,bill,price⟩

theorem identical_first_record :
    (firstCut false).1 = (firstCut true).1 ∧
    recorded (firstCut false) = recorded (firstCut true) := ⟨rfl,rfl⟩

/-- Even an arbitrary decoder of the whole recorded book and listed readings
    cannot return the Circle first-maker guard on both preparations. -/
theorem no_first_record_decoder :
    ¬ ∃ decode : (TiedGrid.Rc → Bool) × Outputs → Bool,
      ∀ b : Bool, decode (recorded (firstCut b)) = guardAt (signStart b) := by
  rintro ⟨decode,h⟩
  have impossible := (h false).symm.trans
    ((congrArg decode identical_first_record.2).trans (h true))
  exact Bool.noConfusion impossible

/-- Reflecting admission of the Circle maker in this same physical writer
    fails on the closed control, where the writer already succeeds. -/
theorem writer_does_not_reflect_circle_guard :
    ¬ ∀ b : Bool, (∃ y, step gTwo gTwo (writer site) (signStart b) y) ↔
      guardAt (signStart b) = true := by
  intro agreement
  have witness := (FirstPairRecord.first_writer_full_service 1 (by norm_num)
    (each_distinction_of_the_one_world_is_fixed_by_what_can_follow 1 (by norm_num))
    site false (signMarks false)).2.2.1
  exact Bool.noConfusion ((agreement false).mp ⟨_,witness⟩)

#print axioms same_quarter
#print axioms guard_on_controls
#print axioms same_server
#print axioms identical_first_record
#print axioms no_first_record_decoder
#print axioms writer_does_not_reflect_circle_guard
end APFOne.CircleGuardTransfer
