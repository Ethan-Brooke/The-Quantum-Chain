import RemoteDonor
import RemoteSwitch

set_option autoImplicit false
set_option maxRecDepth 45000
noncomputable section
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight APFOne.PortExchange
open APFOne.TicksBeforePair (site)
open Matrix APFSib.WorldInst APFSib.WorldJoin APFSib.MTree
open APFOne.RegisterTransfer APFOne.CodedReceiver
namespace APFOne.RemoteTrial

/-- The proposed switch preserves each pair of complex joints, merely
    exchanging owners at the six addresses. This also preserves their total
    quadratic weight and any common complex phase, point by point. -/
theorem exchanged_cells (x : PairState) (p q : V3) :
    let y := RemoteSwitch.exchange x
    (y.1.1.2 p q = x.1.1.2 p q ∧ y.2.1.2 p q = x.2.1.2 p q) ∨
    (y.1.1.2 p q = x.2.1.2 p q ∧ y.2.1.2 p q = x.1.1.2 p q) := by
  dsimp only
  by_cases h : (p,q) ∈ RemotePartition.apertures
  · simp [RemoteSwitch.exchange,RemoteSwitch.redirect,h]
  · simp [RemoteSwitch.exchange,RemoteSwitch.redirect,h]

def approach (r a : Bool) := (RouteSettings.setting a).append ((PortSelector.test a).append (TwoRoutes.route r))

theorem prefix_arrival (r a : Bool) :
    Executes step (approach r a) (RouteService.start GeometricService.source) (WriterBoundary.arrival r a) := by
  have h := RouteService.prepare GeometricService.source r a
  exact (executes_append step _ _ _ _).mpr ⟨_,h.2.1,
    (PortSelector.guard_suffix a a _ _ _).mpr ⟨rfl,h.2.2.1⟩⟩

/-- Both owners are served by the native schedule. The input to that schedule
    is the specified reversible exchange with the blank donor. -/
def schedule : LocalSchedule := .left (FirstPairRecord.fullProtocol site).val.2 (.right RemoteDonor.word .stop)
def owners (r a : Bool) (m : ReferenceEmitter.Marks) : PairState :=
  (GridFollower.terminal r a,RemoteDonor.doneAt (1,1) m)
def original (r a : Bool) (m : ReferenceEmitter.Marks) : PairState :=
  (WriterBoundary.arrival r a,RemoteSwitch.empty m)

theorem process (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (r a : Bool) (m : ReferenceEmitter.Marks) :
    Executes step (approach r a) (RouteService.start GeometricService.source) (original r a m).1 ∧
    schedule.run (RemoteSwitch.exchange (original r a m)) (owners r a m) ∧
    (∀ t ∈ (alignTwo C hr site).carried,
      t.val (APFB01.physicalClass (InClass C gTwo) (owners r a m).1) = true ∧
      t.val (APFB01.physicalClass (InClass C gTwo) (owners r a m).2) = true) ∧
    (owners r a m).2.1.2 = onlyAtJ SpatialReceiver.port site SpatialReceiver.reference := by
  have retained := RemotePartition.retained_service C hc hr r a
  have donate := RemoteDonor.delivered C hc hr (1,1) (1,1) (by decide) r m
  have take : RemoteSwitch.taken (WriterBoundary.arrival r a) m =
      LoadedInlet.blank m (RemoteDonor.inlet (1,1) (1,1) r) := by cases r <;> rfl
  refine ⟨prefix_arrival r a,?_,fun t ht => ⟨retained.2.2.2.2.1 t ht,donate.2.2.2.2.2.2 t ht⟩,rfl⟩
  change schedule.run (RemoteSwitch.exchange (WriterBoundary.arrival r a,RemoteSwitch.empty m)) (owners r a m)
  rw [RemoteSwitch.with_empty,take]
  exact ⟨_,retained.2.1,_,donate.2.2.2.2.1,rfl⟩

theorem register_input (r a : Bool) (m : ReferenceEmitter.Marks) :
    GaussianBypass.orient GaussianBypass.adjustment (represented (owners r a m)) =
      OriginalInlet.chart 0 ((WriterBoundary.arrival r a).1.2 site site) := by
  rw [OriginalInlet.on_original,SourceComparison.owner_data r a false 0]
  rfl

theorem read_at_original (C : NNReal) (hr : Respects C)
    (σ : Fin 4 → Sit) (origin : σ 0 = start) (r a : Bool) (m : ReferenceEmitter.Marks) :
    let x := owners r a m
    let out := leafKM (oneStep σ) (branchLeaf σ 25) *ᵥ represented x
    TaggedReturn.restore .moved (TaggedReturn.shell x) out = some (PortExchange.swap x) ∧
    (PortExchange.swap x).1 = SpatialReceiver.loaded r a ∧
    ((∃ z, Executes step SpatialReceiver.word (PortExchange.swap x).1 z) ↔ r = true) ∧
    (r = true → Executes step SpatialReceiver.word (PortExchange.swap x).1 (SpatialReceiver.after r a) ∧
      step gTwo gTwo SpatialReceiver.readOut (SpatialReceiver.after r a) (SpatialReceiver.after r a) ∧
      ∀ t ∈ (alignTwo C hr site).carried,t.val (APFB01.physicalClass (InClass C gTwo) (SpatialReceiver.after r a)) = true) ∧
    (RemoteDonor.known r a).card = 9 := by
  dsimp only
  have supplied : (RemoteDonor.doneAt (1,1) m).1.2 SpatialReceiver.port site = SpatialReceiver.reference := rfl
  have restored := (PortExchange.transferred r a _ supplied).1
  have reg := SpatialReceiver.registered r a
  change (PortExchange.swap (owners r a m)).1 = _ at restored
  refine ⟨TaggedReturn.same_leaf .moved σ origin _,restored,?_,?_,(RemoteDonor.accounting r a).2⟩
  · rw [restored]; exact reg.2.2.1
  · rintro rfl
    rw [restored]
    obtain ⟨run,read⟩ := (SpatialReceiver.registered true a).2.2.2 rfl
    exact ⟨run,read,SpatialReceiver.task C hr a⟩

end APFOne.RemoteTrial
#print axioms APFOne.RemoteTrial.exchanged_cells
#print axioms APFOne.RemoteTrial.prefix_arrival
#print axioms APFOne.RemoteTrial.process
#print axioms APFOne.RemoteTrial.register_input
#print axioms APFOne.RemoteTrial.read_at_original
