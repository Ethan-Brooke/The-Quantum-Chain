import BeforeFirstJ

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFMark.Inside LawsOfForm
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.RelativeRead
namespace APFOne.OtherTaskProbe

-- The replay checks these two preparation definitions against the previous source.
private def signMarks (turned : Bool) : APFMark.Words.St twoModulators :=
  (fun _ => LawsOfForm.Form.blank, fun j =>
    if j.val = 0 ∨ j.val = 9 ∨ (turned = true ∧ j.val = 13)
    then LawsOfForm.marked else LawsOfForm.Form.blank)

private def signStart (turned : Bool) : St gTwo :=
  FirstPairRecord.start site false (signMarks turned)

def display : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators reportWire)
def displayThenServe : Word Fr gTwo gTwo := .cons display (writeServe site)

theorem bill : resource gTwo ⟨gTwo,displayThenServe⟩ = resource gTwo (pKeepTwo site).val := by
  have raw : resource gTwo ⟨gTwo,writeServe site⟩ = resource gTwo (pKeepTwo site).val :=
    bill_at_every_phase 0 site
  have covered : keptFrag gTwo gTwo gTwo display ⊆ resource gTwo (pKeepTwo site).val := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
    rw [ServingMotion.original_records]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  change keptFrag gTwo gTwo gTwo display ∪ resource gTwo ⟨gTwo,writeServe site⟩ = _
  rw [raw,Finset.union_eq_right.mpr covered]

private theorem answer (turned : Bool) : code (signStart turned) = (!turned,true) := by
  cases turned <;> rfl

/-- On both original preparations, a single relative report, pair maker and
    keeper reaches full paid service. Its first operation already records the
    relative answer on the previously blank listed marks, before the pair. -/
theorem before_pair_on_both (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (turned : Bool) :
    let a := signStart turned
    let cut := report a
    let x := FirstPairRecord.target site cut.2
    let y := ServingMotion.finish x
    reported a = (false,false) ∧ (∀ r, a.1.1 r = false) ∧
    step gTwo gTwo display a cut ∧ (∀ r, cut.1.1 r = false) ∧
    reported cut = (!turned,true) ∧
    step gTwo gTwo (writer site) cut x ∧ x.1.1 (pairKey site) = true ∧
    Executes step (pKeepTwo site).val.2 x y ∧
    pKeepTwo site ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step displayThenServe a y ∧ InClass C gTwo a ⟨gTwo,displayThenServe⟩ ∧
    (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo) y) = true) ∧
    APFB01.physicalClass (InClass C gTwo) y =
      APFB01.physicalClass (InClass C gTwo) (ServingMotion.finish (FirstPairRecord.target site a.2)) ∧
    resource gTwo ⟨gTwo,displayThenServe⟩ = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,displayThenServe⟩) = 3 := by
  dsimp only
  let a := signStart turned
  have showBit : step gTwo gTwo display a (report a) := ⟨trivial,rfl⟩
  obtain ⟨_,paid,first,_,joint,tail,_,full,_,reads,_,_⟩ :=
    FirstPairRecord.first_writer_full_service C hc hr site false (report a).2
  have ran : Executes step displayThenServe a (ServingMotion.finish (FirstPairRecord.target site (report a).2)) :=
    ⟨_,showBit,full⟩
  refine ⟨?_,fun _ => rfl,showBit,fun _ => rfl,(reads_relative a).trans (answer turned),
    first,paid,tail,joint,ran,⟨⟨_,ran⟩,bill ▸ (ServingMotion.admitted_from_start C hc site Finset.univ).2⟩,
    reads,?_,bill,bill ▸ ServingMotion.exact_bill site⟩
  · cases turned <;> rfl
  · apply (ServiceMemory.same_after_service_iff C (FirstPairRecord.target site (report a).2)
      (FirstPairRecord.target site a.2) rfl).2
    intro j
    fin_cases j <;> cases turned <;> rfl

/-- Both runs carry out the full service, but the report prefix disqualifies
    the widened word as a member of the original protocol set. -/
theorem display_is_outside_original_protocols :
    (⟨gTwo,displayThenServe⟩ : WordFrom Fr gTwo) ∉ protocols gTwo := by
  intro hp
  let p : Pr gTwo := ⟨_,hp⟩
  have agree : BeforeRecord.agrees (signStart false) (signStart true) := by
    refine ⟨rfl,?_⟩
    intro i
    fin_cases i <;> rfl
  have actual : Executes step (Word.single display) (signStart false) (report (signStart false)) :=
    ⟨_,⟨trivial,rfl⟩,rfl⟩
  obtain ⟨z,exec,_,same⟩ := BeforeRecord.every_cut p (Word.single display) (writeServe site)
    rfl agree actual
  obtain ⟨_,⟨_,rfl⟩,rfl⟩ := exec
  have e := same (dMarksTwo 0)
  exact Bool.noConfusion e

#print axioms before_pair_on_both
#print axioms display_is_outside_original_protocols
end APFOne.OtherTaskProbe
