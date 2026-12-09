import PrewriteUse
import Source224

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.ByTheTie APFB06.ByTheTie
namespace APFOne.FirstRecordTest

/-- A local control with both single-member outcomes open, but no opposed pair. -/
def equalJoint : TwoWays.Joint2 := (⟨1,0,0,0⟩,⟨0,0,1,0⟩)

noncomputable def equalStart : St gTwo := SeedTransfer.prepared (onlyAtJ site site equalJoint)

theorem equal_outcomes (a b : Bool) : TiedGrid.canBe equalJoint (a,b) ↔ a = b := by
  cases a <;> cases b <;> simp [TiedGrid.canBe, equalJoint, TwoWays.firstOpen,
    TwoWays.secondOpen, TwoWays.gainFirst, MarkWorld.SideOpen]

theorem equal_refuses :
    (¬ ∃ y, step gTwo gTwo (writer site) equalStart y) ∧
    (¬ ∃ y, Executes step (writeServe site) equalStart y) := by
  have refuse : ¬ ∃ y, step gTwo gTwo (writer site) equalStart y := by
    rintro ⟨y,h⟩
    exact h.1 (by rfl)
  exact ⟨refuse, by rintro ⟨_,z,first,_⟩; exact refuse ⟨z,first⟩⟩

/-- No pre-existing joint opposition or grid record is needed. The first writer
    draws the opposition at the exact named occupant; its original suffix serves
    all listed tasks with exactly its original support and paid addresses. -/
theorem first_write_holds_joint_and_serves (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (flip : Bool) :
    let a := FirstPairRecord.start site flip (occTwo site).2
    let x := occTwo site
    let y := ServingMotion.finish x
    let w := FirstPairRecord.fullProtocol site
    (∀ r, a.1.1 r = false) ∧
    (∀ u v, TiedGrid.canBe (a.1.2 site site) (u,v)) ∧
    step gTwo gTwo (writer site) a x ∧ x.1.1 (pairKey site) = true ∧
    WhollyJointByTheTie sideOfWay (foundInTurn (x.1.2 site site)) theTie Finset.univ
      (differ sideOfWay 0 1) ∧
    Executes step (pKeepTwo site).val.2 x y ∧
    Executes step w.val.2 a y ∧ InClass C gTwo a w.val ∧
    w ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo) y) = true) ∧
    (∀ D : Dist gTwo, supportOf gTwo w D = supportOf gTwo (pKeepTwo site) D) ∧
    resource gTwo w.val = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (resource gTwo w.val) = 3 := by
  dsimp only
  obtain ⟨blank,paid,first,_,_,tail,_,whole,adm,served,bill,price⟩ :=
    FirstPairRecord.first_writer_full_service C hc hr site flip (occTwo site).2
  obtain ⟨support,member⟩ := FirstPairRecord.complete_joint C hr site
  refine ⟨blank,?_,first,paid,?_,tail,whole,adm,member,served,support,bill,price⟩
  · exact (FirstPairRecord.genuine_formation flip).1
  · exact what_can_be_found_in_turn_from_the_tie_is_wholly_joint_by_the_tie site

/-- Both preparations leave either side open in each member and start with the
    same books and marks. This exact first fragment accepts only the product. -/
theorem same_member_options_different_first_step (flip : Bool) :
    let a := FirstPairRecord.start site flip (occTwo site).2
    a.1.1 = equalStart.1.1 ∧ a.2 = equalStart.2 ∧
    (∀ b, TiedGrid.canBe (a.1.2 site site) (b,b) ∧
          TiedGrid.canBe (equalStart.1.2 site site) (b,b)) ∧
    step gTwo gTwo (writer site) a (occTwo site) ∧
    (¬ ∃ y, step gTwo gTwo (writer site) equalStart y) := by
  dsimp only
  exact ⟨rfl,rfl,fun b => ⟨(FirstPairRecord.genuine_formation flip).1 b b,
    (equal_outcomes b b).2 rfl⟩,
    (FirstPairRecord.named_and_blank site flip).1,equal_refuses.1⟩

#print axioms equal_refuses
#print axioms first_write_holds_joint_and_serves
#print axioms same_member_options_different_first_step
end APFOne.FirstRecordTest
