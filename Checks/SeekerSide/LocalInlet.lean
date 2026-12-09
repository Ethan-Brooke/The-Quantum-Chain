import SourceHandoff

set_option autoImplicit false
set_option maxRecDepth 20000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site low high)
open APFMark.Inside (twoModulators)

namespace APFOne.LoadedInlet

/-- Two separated source packets for one row of the desired joint. Each packet
holds its own complex component. The second follows the path with two further
quarter turns, so the input has the opposite sign. -/
def packets (n : Num4) (q : V3) : Num4 :=
  if q = low then ⟨n.r,n.x,0,0⟩ else
  if q = high then ⟨-n.y,-n.z,0,0⟩ else ⟨0,0,0,0⟩

def source (j : TwoWays.Joint2) : JField := fun p q =>
  if p = site then (packets j.1 q,packets j.2 q) else zeroJ

def fly (F : JField) : JField := tickSecond 0 (tickSecond 2 (tickSecond 1 F))

private theorem row_arrives (n : Num4) :
    MarkGrid.tickField 0 (MarkGrid.tickField 2 (MarkGrid.tickField 1 (packets n))) site = n := by
  cases n
  apply Num4.ext <;>
    norm_num [MarkGrid.tickField,MarkWorld.relay,packets,MarkGrid.behind,MarkGrid.ahead,site,low,high,
      V3.mk.injEq]

theorem exact_local_delivery (j : TwoWays.Joint2) :
    source j site site = zeroJ ∧ fly (source j) site site = j := by
  constructor
  · simp [source,packets,site,low,high,zeroJ]
  · change (MarkGrid.tickField 0 (MarkGrid.tickField 2 (MarkGrid.tickField 1
        (fun q => (source j site q).1))) site,
      MarkGrid.tickField 0 (MarkGrid.tickField 2 (MarkGrid.tickField 1
        (fun q => (source j site q).2))) site) = j
    simp only [source,if_true,row_arrives]

def blank (marks : APFMark.Words.St twoModulators) (F : JField) : St gTwo :=
  ((fun _ => false,F),marks)

/-- The original three native ticks, for any original modulator state. -/
theorem executes_preparation (j : TwoWays.Joint2) (marks : APFMark.Words.St twoModulators) :
    Executes step SourceHandoff.ingress (blank marks (source j)) (blank marks (fly (source j))) ∧
    charge SourceHandoff.ingress = ∅ := by
  exact ⟨⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,SourceHandoff.free⟩

private theorem writes_exact (j : TwoWays.Joint2) (cut : gainPair false j = TwoWays.singlet)
    (marks : APFMark.Words.St twoModulators) :
    step gTwo gTwo (writer site) (blank marks (fly (source j))) (FirstPairRecord.target site marks) := by
  constructor
  · change gainPair false (fly (source j) site site) ≠ zeroJ
    rw [(exact_local_delivery j).2,cut]
    decide
  · symm
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · change Function.update (fun _ => false) (pairKey site) true = fun r => decide (r = pairKey site)
      funext r
      by_cases h : r = pairKey site
      · subst r; simp
      · simp [h]
    · change madePairF site false (fly (source j)) = tiedAt site
      simp only [madePairF,(exact_local_delivery j).2,cut,tiedAt]

def preparedServer : Pr gTwo :=
  ⟨⟨gTwo,SourceHandoff.ingress.append (writeServe site)⟩, by
    let gw : Word TiedGrid.Fr (0,0) (0,0) :=
      .cons (.tick2 (0,0)) (.cons (.tick2 (0,1)) (.cons (.tick2 (0,2))
        (.cons (.mkPair (0,0) site false) (TiedGrid.pKeep site).val.2)))
    refine ⟨⟨(0,0),gw⟩,?_,(APFMark.Words.pOf twoModulators
      (APFMark.Inside.marksAt twoModulators Finset.univ)).val,Subtype.property _,rfl⟩
    intro r hr
    change r ∈ (∅ : Finset _) ∪ (∅ ∪ (∅ ∪ ({pairKey site} ∪ ({pairKey site} ∪ ∅)))) at hr
    have key : r = pairKey site := by simpa using hr
    exact ⟨Sum.inr (site,false),key⟩⟩

theorem bill : resource gTwo preparedServer.val = resource gTwo (pKeepTwo site).val := by
  change charge (SourceHandoff.ingress.append (writeServe site)) = _
  rw [charge_append,SourceHandoff.free,Finset.empty_union]
  exact bill_at_every_phase 0 site

theorem full_joint (C : NNReal) (hr : Respects C) :
    (∀ D : Dist gTwo, supportOf gTwo preparedServer D = supportOf gTwo (pKeepTwo site) D) ∧
    preparedServer ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried := by
  have maintained : maint gTwo preparedServer = maint gTwo (pKeepTwo site) :=
    congrArg (fun rs : Finset (Rec gTwo) => (rs : Set (Rec gTwo))) bill
  have same (D : Dist gTwo) : supportOf gTwo preparedServer D = supportOf gTwo (pKeepTwo site) D := by
    simp only [supportOf,maintained]
  refine ⟨same,?_⟩
  intro t ht
  obtain ⟨w,sub,read,use⟩ := InstalledUse.full_joint_with_actual_use C hr site t ht
  exact ⟨w,maintained.symm ▸ sub,read,use.trans (same _).symm⟩

/-- The two-packet source is supplied. The entire preparation thereafter is
executed and priced, and the literal original writer/keeper runs after it. -/
theorem delivered_and_served (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (j : TwoWays.Joint2) (cut : gainPair false j = TwoWays.singlet)
    (marks : APFMark.Words.St twoModulators) :
    let pre := blank marks (source j)
    let arrival := blank marks (fly (source j))
    let target := FirstPairRecord.target site marks
    let y := ServingMotion.finish target
    Executes step SourceHandoff.ingress pre arrival ∧ (∀ r, arrival.1.1 r = false) ∧
    arrival.1.2 site site = j ∧ step gTwo gTwo (writer site) arrival target ∧
    Executes step (FirstPairRecord.fullProtocol site).val.2 arrival y ∧
    InClass C gTwo arrival (FirstPairRecord.fullProtocol site).val ∧
    Executes step preparedServer.val.2 pre y ∧ InClass C gTwo pre preparedServer.val ∧
    (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo) y) = true) ∧
    (∀ D : Dist gTwo, supportOf gTwo preparedServer D = supportOf gTwo (pKeepTwo site) D) ∧
    preparedServer ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    resource gTwo preparedServer.val = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (resource gTwo preparedServer.val) = 3 := by
  dsimp only
  have inbound := (executes_preparation j marks).1
  have first := writes_exact j cut marks
  have paid : (FirstPairRecord.target site marks).1.1 (pairKey site) = true :=
    (FirstPairRecord.first_writer_full_service C hc hr site false marks).2.1
  have tail := (ServingMotion.executes_iff site _ _).mpr ⟨paid,rfl⟩
  have served : Executes step (writeServe site) (blank marks (fly (source j)))
      (ServingMotion.finish (FirstPairRecord.target site marks)) := ⟨_,first,tail⟩
  have whole : Executes step preparedServer.val.2 (blank marks (source j))
      (ServingMotion.finish (FirstPairRecord.target site marks)) :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,served⟩
  have price := (ServingMotion.admitted_from_start C hc site Finset.univ).2
  exact ⟨inbound,fun _ => rfl,(exact_local_delivery j).2,first,served,
    ⟨⟨_,served⟩,(bill_at_every_phase 0 site) ▸ price⟩,whole,⟨⟨_,whole⟩,bill ▸ price⟩,
    FamilyRepair.established C hr site _ paid,(full_joint C hr).1,(full_joint C hr).2,
    bill,bill ▸ ServingMotion.exact_bill site⟩

end APFOne.LoadedInlet

#print axioms APFOne.LoadedInlet.exact_local_delivery
#print axioms APFOne.LoadedInlet.executes_preparation
#print axioms APFOne.LoadedInlet.bill
#print axioms APFOne.LoadedInlet.full_joint
#print axioms APFOne.LoadedInlet.delivered_and_served
