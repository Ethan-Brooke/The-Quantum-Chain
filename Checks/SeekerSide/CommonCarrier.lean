import SixContributors
import Theorems.Thm_APFPaper6_two_ways_on_the_grid_each_moves_by_the_rule_and_a_pair_is_carried_as_a_pair

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight APFOne.SixContributors
open APFOne.TicksBeforePair (site)
namespace APFOne.CommonCarrier

def whole (r : Bool) := SixContributors.read (raw r)
def remainder (r : Bool) := SixContributors.read (RemotePartition.keepField (raw r))


/-- A shuffle of the two native tick lists records the field updates in
    firing order. Each way retains its prescribed sequence of headings. -/
inductive Shuffle : List (Fin 3) → List (Fin 3) → JField → JField → Prop where
  | done (F : JField) : Shuffle [] [] F F
  | first {ks ls : List (Fin 3)} {F G : JField} (k : Fin 3) :
      Shuffle ks ls (tickFirst k F) G → Shuffle (k :: ks) ls F G
  | second {ks ls : List (Fin 3)} {F G : JField} (l : Fin 3) :
      Shuffle ks ls (tickSecond l F) G → Shuffle ks (l :: ls) F G

private def firsts : List (Fin 3) → JField → JField
  | [], F => F
  | k :: ks, F => firsts ks (tickFirst k F)

private def seconds : List (Fin 3) → JField → JField
  | [], F => F
  | l :: ls, F => seconds ls (tickSecond l F)

private theorem commute (ks : List (Fin 3)) (l : Fin 3) (F : JField) :
    firsts ks (tickSecond l F) = tickSecond l (firsts ks F) := by
  induction ks generalizing F with
  | nil => rfl
  | cons k ks ih =>
    simp only [firsts,the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order,ih]

private theorem normal {ks ls : List (Fin 3)} {F G : JField} (h : Shuffle ks ls F G) :
    G = seconds ls (firsts ks F) := by
  induction h with
  | done => rfl
  | first k more ih => exact ih
  | second l more ih => simpa only [commute,seconds] using ih

theorem every_gather_order {F G : JField} (order : Shuffle [1,2,0] [1,2,0] F G) :
    G = RemoteTransport.gather F :=
  normal order

abbrev Amp := GeometricPackets.Amp

/-- The amplitude parameter in the existing donor-emitter calibration. -/
def effective (r : Bool) : Amp := if r then (4,4) else (0,4)

theorem checksums (r : Bool) :
    whole r = CornerScalar.joint (RemoteDonor.gain (effective r)) TwoWays.singlet ∧
    remainder r = CornerScalar.joint (if r then (6,-6) else (6,2)) TwoWays.singlet := by
  cases r <;> decide +kernel

theorem arrival (r a : Bool) : WriterBoundary.arrival r a =
    LoadedInlet.blank (LoadedResult.ctrl a).2 (raw r) := by cases r <;> rfl

theorem whole_service (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (r a : Bool) :
    let m := (LoadedResult.ctrl a).2
    let A := effective r
    let ready := LoadedInlet.blank m (RemoteTransport.gather (raw r))
    let S := RemoteDonor.server
    Executes step RemoteDonor.collect (WriterBoundary.arrival r a) ready ∧
    step gTwo gTwo (writer site) ready (RemoteDonor.cut A m) ∧
    Executes step S.val.2 ready (RemoteDonor.served A m) ∧ InClass C gTwo ready S.val ∧
    S ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo) (RemoteDonor.served A m)) = true) ∧
    resource gTwo S.val = resource gTwo (pKeepTwo site).val ∧ calibration gTwo (resource gTwo S.val) = 3 ∧
    Executes step RemoteDonor.word (WriterBoundary.arrival r a) (RemoteDonor.doneAt A m) ∧
    (RemoteDonor.doneAt A m).1.2 ReferenceEmitter.port site = PrewriteReference.formatRef (if r then (8,8) else (0,8)) := by
  dsimp only
  let A := effective r
  let m := (LoadedResult.ctrl a).2
  have nz : A ≠ (0,0) := by cases r <;> decide +kernel
  have gain_nz : RemoteDonor.gain A ≠ (0,0) := by cases r <;> decide +kernel
  obtain ⟨_,_,write,_,_,_,_,member,go,adm,task,_,bill,price⟩ :=
    ScaledService.service_from_scaled_filter C hc hr site _ _ gain_nz (checksums r).1 m
  have emit : Executes step DonorCalibration.loop (RemoteDonor.served A m) (RemoteDonor.doneAt A m) :=
    (congrArg (fun x => Executes step DonorCalibration.loop x (RemoteDonor.doneAt A m)) (RemoteDonor.pose_served A m)).mpr
      (RemoteEmitter.emit (RemoteDonor.served A m).1.1 (RemoteDonor.served A m).2 A nz)
  have start := RemoteDonor.collect_run (raw r) m
  rw [arrival]
  refine ⟨start,write,go,adm,member,task,bill,price,(executes_append step _ _ _ _).mpr
    ⟨_,start,(executes_append step _ _ _ _).mpr ⟨_,go,emit⟩⟩,?_⟩
  cases r <;> rfl

theorem price (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (r a : Bool) :
    InClass C gTwo (WriterBoundary.arrival r a) ⟨gTwo,RemoteDonor.word⟩ ↔ 3 ≤ C := by
  obtain ⟨_,_,_,_,_,_,_,_,ran,_⟩ := whole_service C hc hr r a
  have cost := (RemoteDonor.accounting r a).1
  constructor
  · intro ok
    have room := ok.2
    change calibration gTwo (charge RemoteDonor.word) ≤ C + 2 at room
    rw [cost] at room
    exact le_of_add_le_add_right (show (3 : NNReal) + 2 ≤ C + 2 from (by norm_num : (3 : NNReal) + 2 = 5) ▸ room)
  · intro room
    refine ⟨⟨_,ran⟩,?_⟩
    change calibration gTwo (charge RemoteDonor.word) ≤ C + 2
    rw [cost]
    calc (5 : NNReal) = 3 + 2 := by norm_num
         _ ≤ C + 2 := add_le_add room le_rfl

private def residual (r : Bool) : Amp := if r then (1,-1) else (1,0)

private theorem factor (r : Bool) (m : ReferenceEmitter.Marks) :
    RemoteDonor.cut (effective r) m = CornerScalar.state (8,0)
      (CornerScalar.state (residual r) (FirstPairRecord.target site m)) := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext p q
  have any_joint (J : TwoWays.Joint2) :
      CornerScalar.joint (RemoteDonor.gain (effective r)) J =
        CornerScalar.joint (8,0) (CornerScalar.joint (residual r) J) := by
    cases r <;> apply Prod.ext <;> apply Num4.ext <;>
      simp [effective,residual,RemoteDonor.gain,CornerScalar.joint,CornerScalar.num,TwoWays.cmul] <;> ring
  exact any_joint _

private theorem reached {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (go : Executes step w x y) : FieldContinuation.terminal w x = y := by
  induction w with
  | nil => exact go
  | cons f tail ih =>
    obtain ⟨_,⟨_,rfl⟩,rest⟩ := go
    exact ih rest

/-- Any executed suffix on this same owner retains the factor eight, even
    if the word, endpoint, resource and spatial query depend on the trial. -/
theorem suffix_multiple (r : Bool) (m : ReferenceEmitter.Marks) {h : Ctx} (w : Word Fr gTwo h)
    {y : St h} (go : Executes step w (RemoteDonor.cut (effective r) m) y) :
    ∃ z : St h, y = CornerScalar.state (8,0) z := by
  have eq := reached w go
  rw [factor,FieldContinuation.terminal_scaled] at eq
  exact ⟨_,eq.symm⟩

theorem no_exact_return (r : Bool) (m : ReferenceEmitter.Marks) {h : Ctx} (w : Word Fr gTwo h)
    {y : St h} (go : Executes step w (RemoteDonor.cut (effective r) m) y) (p q : V3) :
    y.1.2 p q ≠ SpatialReceiver.reference := by
  obtain ⟨z,rfl⟩ := suffix_multiple r m w go
  intro eq
  have k := congrArg (fun J : TwoWays.Joint2 => J.1.r) eq
  change 8 * (z.1.2 p q).1.r - 0 * (z.1.2 p q).1.x = 2 at k
  omega

end APFOne.CommonCarrier
#print axioms APFOne.CommonCarrier.checksums
#print axioms APFOne.CommonCarrier.whole_service
#print axioms APFOne.CommonCarrier.price
#print axioms APFOne.CommonCarrier.suffix_multiple
#print axioms APFOne.CommonCarrier.no_exact_return
#print axioms APFOne.CommonCarrier.every_gather_order
