import FirstRecordTest
import FormedResponse
import ServerCuts

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFMark.Inside
open APFOne.TurnWriter APFOne.OccupiedFlight APFOne.TicksBeforePair
open APFOne.FormedResponse (coords)
open APFPaper5.K3 (coordQuarter)
namespace APFOne.BeforeFirstJ

/-- The signed reading used in the named response never accidentally equals
    its own quarter turn, even when the modulator has not been settled. -/
theorem quarter_moves_signed_reading (x : St gTwo) : coordQuarter (coords x) ≠ coords x := by
  intro fixed
  have twice : coordQuarter (coordQuarter (coords x)) = coords x :=
    (congrArg coordQuarter fixed).trans fixed
  have neg : coords x = -coords x := twice.symm.trans
    (the_carriers_quarter_turn_has_square_minus_one_and_keeps_the_form.1 _)
  have first := congrArg (fun z : ℝ × ℝ × ℝ × ℝ => z.1) neg
  change signOf ((readsCell (secondOf x.2)).2 3) = -signOf ((readsCell (secondOf x.2)).2 3) at first
  cases b : (readsCell (secondOf x.2)).2 3 <;> norm_num [b, signOf] at first

/-- Every successful primitive pair write keeps the very signed reading on
    which the named response realizes J. -/
theorem writer_keeps_signed_reading (p : V3) {x y : St gTwo}
    (taken : step gTwo gTwo (writer p) x y) :
    coords y = coords x ∧ coords y ≠ coordQuarter (coords x) := by
  obtain ⟨_,rfl⟩ := taken
  exact ⟨rfl, Ne.symm (quarter_moves_signed_reading x)⟩

/-- Same full protocol, exact named intermediate and finish, every carried
    test and support, and a first write without the signed turn. -/
theorem named_word_first_write (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (flip : Bool) :
    let a := FirstPairRecord.start site flip (occTwo site).2
    let x := occTwo site
    let y := ServingMotion.finish x
    let w := FirstPairRecord.fullProtocol site
    w.val.2 = Word.cons (writer site) (pKeepTwo site).val.2 ∧
    (∀ r, a.1.1 r = false) ∧
    step gTwo gTwo (writer site) a x ∧ x.1.1 (pairKey site) = true ∧
    coords x = coords a ∧ coords x ≠ coordQuarter (coords a) ∧
    w ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo a w.val ∧ Executes step w.val.2 a y ∧
    (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo) y) = true) ∧
    (∀ D : Dist gTwo, supportOf gTwo w D = supportOf gTwo (pKeepTwo site) D) ∧
    resource gTwo w.val = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (resource gTwo w.val) = 3 := by
  obtain ⟨blank,_,first,paid,_,_,ran,adm,member,served,support,bill,price⟩ :=
    FirstRecordTest.first_write_holds_joint_and_serves C hc hr flip
  obtain ⟨same,different⟩ := writer_keeps_signed_reading site first
  exact ⟨rfl,blank,first,paid,same,different,member,adm,ran,served,support,bill,price⟩

/-- A second start for the identical complete word has all three listed
    readings false. The maker draws the first pair and the keeper serves the
    same carried family; this intermediate has blank spectator marks. -/
theorem all_three_blank_first_write (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (flip : Bool) :
    let marks := (ServingMotion.start site ∅).2
    let a := FirstPairRecord.start site flip marks
    let x := FirstPairRecord.target site marks
    let y := ServingMotion.finish x
    let w := FirstPairRecord.fullProtocol site
    (∀ r, a.1.1 r = false) ∧ (dGridTwo site).val a = false ∧
    (∀ i, (dMarksTwo i).val a = false ∧ (dMarksTwo i).val x = false) ∧
    step gTwo gTwo (writer site) a x ∧ x.1.1 (pairKey site) = true ∧
    coords x = coords a ∧ coords x ≠ coordQuarter (coords a) ∧
    w ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧ InClass C gTwo a w.val ∧
    Executes step w.val.2 a y ∧
    (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo) y) = true) ∧
    resource gTwo w.val = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (resource gTwo w.val) = 3 := by
  obtain ⟨blank,paid,first,_,_,_,_,ran,adm,served,bill,price⟩ :=
    FirstPairRecord.first_writer_full_service C hc hr site flip (ServingMotion.start site ∅).2
  have absent := (FirstPairRecord.named_and_blank site flip).2
  obtain ⟨same,different⟩ := writer_keeps_signed_reading site first
  exact ⟨blank,absent.2.1,fun i => ⟨(absent.1 i).1,(absent.1 i).1⟩,first,paid,same,different,
    (FirstPairRecord.complete_joint C hr site).2,adm,ran,served,bill,price⟩

/-- Two unrecorded preparations with identical local product and listed
    readings. Only the internal cell for the first signed component differs. -/
private def signMarks (turned : Bool) : APFMark.Words.St twoModulators :=
  (fun _ => LawsOfForm.Form.blank, fun j =>
    if j.val = 0 ∨ j.val = 9 ∨ (turned = true ∧ j.val = 13)
    then LawsOfForm.marked else LawsOfForm.Form.blank)

private def signStart (turned : Bool) : St gTwo :=
  FirstPairRecord.start site false (signMarks turned)

/-- "Use" can mean responding to a pre-existing signed difference without
    rotating it. At these physically different blank inputs the coordinates
    differ by exactly J, yet every original protocol has the same prefix
    admission and matching readings for every declared distinction. -/
theorem prewrite_quarter_related_controls (C : NNReal) :
    ∃ a b : St gTwo,
    (∀ r, a.1.1 r = false ∧ b.1.1 r = false) ∧
    (∀ i, (dMarksTwo i).val a = false ∧ (dMarksTwo i).val b = false) ∧
    a.1 = b.1 ∧ coords b = coordQuarter (coords a) ∧ coords a ≠ coords b ∧
    APFB01.physicalClass (InClass C gTwo) a ≠ APFB01.physicalClass (InClass C gTwo) b ∧
    (∀ p : Pr gTwo, ∀ {h : Ctx} (u : Word Fr gTwo h) (v : Word Fr h p.val.1),
      p.val.2 = u.append v →
      (InClass C gTwo a ⟨h,u⟩ ↔ InClass C gTwo b ⟨h,u⟩) ∧
      ∀ z : St h, Executes step u a z →
        ∃ z' : St h, Executes step u b z' ∧ ∀ d : Dist h, d.val z = d.val z') ∧
    (∀ x ∈ ([a,b] : List (St gTwo)), 1 ≤ C → ∀ hr : Respects C,
      let w := FirstPairRecord.fullProtocol site
      w ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧ InClass C gTwo x w.val ∧
      (∃ y, Executes step w.val.2 x y ∧ ∀ t ∈ (alignTwo C hr site).carried,
        t.val (APFB01.physicalClass (InClass C gTwo) y) = true) ∧
      resource gTwo w.val = resource gTwo (pKeepTwo site).val ∧
      calibration gTwo (resource gTwo w.val) = 3) := by
  have agree : BeforeRecord.agrees (signStart false) (signStart true) := by
    refine ⟨rfl,?_⟩
    intro i
    fin_cases i <;> rfl
  have rot : coords (signStart true) = coordQuarter (coords (signStart false)) := by
    change ((-1,1,0,0) : ℝ × ℝ × ℝ × ℝ) = (-(1:ℝ),1,-(0:ℝ),0)
    simp
  have distinct : APFB01.physicalClass (InClass C gTwo) (signStart false) ≠
      APFB01.physicalClass (InClass C gTwo) (signStart true) := by
    intro eq
    have profile := congrArg (Quot.lift (InClass C gTwo) (fun _ _ k => k)) eq
    have cell := (ReturnTest.same_profile_reads_all_cells C _ _ profile).2 13
    exact Bool.noConfusion cell
  refine ⟨signStart false,signStart true,fun _ => ⟨rfl,rfl⟩,?_,rfl,rot,?_,distinct,?_,?_⟩
  · intro i
    fin_cases i <;> exact ⟨rfl,rfl⟩
  · simpa only [rot] using Ne.symm (quarter_moves_signed_reading (signStart false))
  · intro p h u v split
    exact ⟨BeforeRecord.prefix_admission C p u v split agree,fun z ran => by
      obtain ⟨z',run',_,same⟩ := BeforeRecord.every_cut p u v split agree ran
      exact ⟨z',run',same⟩⟩
  · have service (bit : Bool) (hc : 1 ≤ C) (hr : Respects C) :=
      FirstPairRecord.first_writer_full_service C hc hr site false (signMarks bit)
    intro x mem hc hr
    have forBit (bit : Bool) := service bit hc hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    all_goals
      obtain ⟨_,_,_,_,_,_,_,ran,adm,served,bill,price⟩ := forBit _
      exact ⟨(FirstPairRecord.complete_joint C hr site).2,adm,⟨_,ran,served⟩,bill,price⟩

#print axioms prewrite_quarter_related_controls

#print axioms writer_keeps_signed_reading
#print axioms named_word_first_write
#print axioms all_three_blank_first_write
end APFOne.BeforeFirstJ
