import RemoteTransport
import RemoteEmitter

set_option autoImplicit false
set_option maxRecDepth 45000
set_option maxHeartbeats 2500000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.ReferenceEmitter (Book Marks pose put port mid)
namespace APFOne.RemoteDonor
abbrev Amp := GeometricPackets.Amp

def inlet (A B : Amp) (r : Bool) := RemotePartition.takeField (PrewriteReference.response A B r)
def collect := (TwoRoutes.route true).append (TwoRoutes.route false)
def server := FirstPairRecord.fullProtocol site
def word := collect.append (server.val.2.append DonorCalibration.loop)

def gain (A : Amp) : Amp := (2*A.2,-2*A.1)
def cut (A : Amp) (m : Marks) := CornerScalar.state (gain A) (FirstPairRecord.target site m)
def served (A : Amp) (m : Marks) := ServingMotion.finish (cut A m)
def finalBook (A : Amp) (m : Marks) : Book :=
  put (put (served A m).1.1 mid false) port true
def doneAt (A : Amp) (m : Marks) := pose (finalBook A m) (served A m).2 port
    (PrewriteReference.formatRef (2*A.1,2*A.2))

theorem collect_run (F : JField) (m : Marks) : Executes step collect
    (LoadedInlet.blank m F) (LoadedInlet.blank m (RemoteTransport.gather F)) := by
  exact (executes_append step _ _ _ _).mpr ⟨_,TwoRoutes.run_from true m F,TwoRoutes.run_from false m _⟩

private theorem nz_gain (A : Amp) (nz : A ≠ (0,0)) : gain A ≠ (0,0) := by
  rintro h; apply nz
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  rcases A with ⟨x,y⟩
  change 2*y = 0 at h₁
  change -2*x = 0 at h₂
  exact Prod.ext (by omega) (by omega)

theorem first_record_iff (A B : Amp) (r : Bool) (m : Marks) :
    runs (writer site) (LoadedInlet.blank m (RemoteTransport.gather (inlet A B r))) ↔ A ≠ (0,0) := by
  change gainPair false (RemoteTransport.gather (inlet A B r) site site) ≠ zeroJ ↔ _
  have signal : gainPair false (RemoteTransport.gather (inlet A B r) site site) =
      CornerScalar.joint (gain A) TwoWays.singlet := RemoteTransport.source_signal A B r
  rw [signal]
  constructor
  · rintro live rfl
    exact live rfl
  · exact fun nz => ScaledService.nonzero_singlet _ (nz_gain _ nz)

theorem pose_served (A : Amp) (m : Marks) :
    served A m = pose (served A m).1.1 (served A m).2 site
      (CornerScalar.joint (gain A) TwoWays.singlet) :=
  Prod.ext (Prod.ext rfl (CornerScalar.localized (gain A) site site TwoWays.singlet).symm) rfl

theorem delivered (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (A B : Amp) (nz : A ≠ (0,0))
    (r : Bool) (m : Marks) :
    let F := inlet A B r
    let ready := LoadedInlet.blank m (RemoteTransport.gather F)
    step gTwo gTwo (writer site) ready (cut A m) ∧
    Executes step server.val.2 ready (served A m) ∧
    server ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    (∀ t ∈ (alignTwo C hr site).carried,t.val (APFB01.physicalClass (InClass C gTwo) (served A m)) = true) ∧
    Executes step word (LoadedInlet.blank m F) (doneAt A m) ∧
    (doneAt A m).1.2 = onlyAtJ port site (PrewriteReference.formatRef (2*A.1,2*A.2)) ∧
    (∀ t ∈ (alignTwo C hr site).carried,t.val (APFB01.physicalClass (InClass C gTwo) (doneAt A m)) = true) := by
  dsimp only
  have signal : gainPair false (RemoteTransport.gather (inlet A B r) site site) =
      CornerScalar.joint (gain A) TwoWays.singlet := RemoteTransport.source_signal A B r
  obtain ⟨_,_,write,_,_,_,_,member,go,_,task,_,_,_⟩ :=
    ScaledService.service_from_scaled_filter C hc hr site _ _ (nz_gain A nz) signal m
  have emit : Executes step DonorCalibration.loop (served A m) (doneAt A m) :=
    (congrArg (fun x => Executes step DonorCalibration.loop x (doneAt A m)) (pose_served A m)).mpr
      (RemoteEmitter.emit (served A m).1.1 (served A m).2 A nz)
  refine ⟨write,go,member,task,(executes_append step _ _ _ _).mpr
    ⟨_,collect_run _ _,(executes_append step _ _ _ _).mpr ⟨_,go,emit⟩⟩,rfl,?_⟩
  let y := pose (finalBook A m) m port (PrewriteReference.formatRef (2*A.1,2*A.2))
  have paid : y.1.1 (pairKey site) = true := by rfl
  exact FamilyRepair.established C hr site y paid

theorem same_addresses (b : Bool) : charge word = resource gTwo ⟨gTwo,ReferenceEmitter.network b⟩ := by
  have old : charge server.val.2 = resource gTwo (pKeepTwo site).val :=
    bill_at_every_phase 0 site
  rw [(ReferenceEmitter.total_bill b).1]
  have free : charge collect = ∅ := by
    rw [collect,charge_append,TwoRoutes.free,TwoRoutes.free,Finset.empty_union]
  have rest : charge (server.val.2.append DonorCalibration.loop) =
      charge server.val.2 ∪ charge DonorCalibration.loop := charge_append (show Word Fr gTwo gTwo from server.val.2) DonorCalibration.loop
  rw [word,charge_append,free,Finset.empty_union,rest,old,DonorCalibration.loop_charge,Finset.union_comm]
  simp

noncomputable def known (r a : Bool) : Finset ReferenceNetwork.Address :=
  ((resource gTwo ⟨gTwo,PortService.history a a r⟩) ∪ charge SpatialReceiver.word).disjSum (charge word)

theorem accounting (r a : Bool) : calibration gTwo (charge word) = 5 ∧ (known r a).card = 9 := by
  rw [known,same_addresses false]
  exact ⟨(ReferenceEmitter.total_bill false).2, ReferenceNetwork.known_bill r a false⟩

theorem admitted_iff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (A B : Amp) (nz : A ≠ (0,0))
    (r : Bool) (m : Marks) :
    InClass C gTwo (LoadedInlet.blank m (inlet A B r)) ⟨gTwo,word⟩ ↔ 3 ≤ C := by
  have price := (accounting r false).1
  have go := (delivered C hc hr A B nz r m).2.2.2.2.1
  constructor
  · intro paid
    have room := paid.2
    change calibration gTwo (charge word) ≤ C + 2 at room
    rw [price] at room
    exact le_of_add_le_add_right (show (3 : NNReal) + 2 ≤ C + 2 from (by norm_num : (3 : NNReal) + 2 = 5) ▸ room)
  · intro room
    refine ⟨⟨_,go⟩,?_⟩
    change calibration gTwo (charge word) ≤ C + 2
    rw [price]
    calc (5 : NNReal) = 3 + 2 := by norm_num
         _ ≤ C + 2 := add_le_add room le_rfl

end APFOne.RemoteDonor
#print axioms APFOne.RemoteDonor.collect_run
#print axioms APFOne.RemoteDonor.first_record_iff
#print axioms APFOne.RemoteDonor.delivered
#print axioms APFOne.RemoteDonor.accounting
#print axioms APFOne.RemoteDonor.admitted_iff
