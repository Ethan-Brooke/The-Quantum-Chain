import EndpointTarget
import PrewriteUse

set_option autoImplicit false
set_option maxRecDepth 20000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site low high)
open APFMark.Inside (twoModulators)

namespace APFOne.SourceHandoff

/-- An integer upstream row for the existing relay. The two inverse shifts
collect the components which the next tick sends to different neighbors. -/
private def upstreamRow (k : Fin 3) (f : V3 → Num4) (p : V3) : Num4 :=
  let a := f (MarkGrid.ahead k p)
  let b := f (MarkGrid.behind k p)
  ⟨a.r + b.y, a.x + b.z, a.x - b.z, b.y - a.r⟩

private theorem neighbors (k : Fin 3) (p : V3) :
    MarkGrid.ahead k (MarkGrid.behind k p) = p ∧
    MarkGrid.behind k (MarkGrid.ahead k p) = p := by
  obtain ⟨v,h⟩ := k
  have choices : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases choices with rfl|rfl|rfl <;> cases p <;> simp [MarkGrid.ahead, MarkGrid.behind]

private theorem forwardRow (k : Fin 3) (f : V3 → Num4) (p : V3) :
    MarkGrid.tickField k (upstreamRow k f) p = ScaleProfile.num 2 (f p) := by
  apply Num4.ext <;>
    simp [MarkGrid.tickField,MarkWorld.relay,upstreamRow,ScaleProfile.num,
      (neighbors k p).1,(neighbors k p).2] <;> ring

private def upstreamField (k : Fin 3) (F : JField) : JField := fun p q =>
  (upstreamRow k (fun r => (F p r).1) q, upstreamRow k (fun r => (F p r).2) q)

private theorem forwardField (k : Fin 3) (F : JField) :
    tickSecond k (upstreamField k F) = ScaleProfile.field 2 F := by
  funext p q
  exact Prod.ext (forwardRow k (fun r => (F p r).1) q) (forwardRow k (fun r => (F p r).2) q)

/-- The heading returns to zero after this flight. -/
def inlet (F : JField) : JField := upstreamField 1 (upstreamField 2 (upstreamField 0 F))

private def flight (F : JField) : JField := tickSecond 0 (tickSecond 2 (tickSecond 1 F))

theorem flight_delivers (F : JField) : flight (inlet F) = ScaleProfile.field 8 F := by
  unfold flight inlet
  rw [forwardField,(ScaleProfile.tick 2 2 _).2,forwardField,
    (ScaleProfile.tick 2 0 _).2,(ScaleProfile.tick 2 0 _).2,forwardField]
  funext p q
  apply Prod.ext <;> apply Num4.ext <;> simp [ScaleProfile.field,ScaleProfile.joint,ScaleProfile.num] <;> ring

def ingress : Word Fr gTwo gTwo :=
  liftGrid twoModulators (.cons (.tick2 (0,0)) (.cons (.tick2 (0,1)) (.cons (.tick2 (0,2)) (.nil _))))

theorem free : charge ingress = ∅ := by
  simp [ingress,liftGrid,charge,keptByFragments,keptFrag,TiedGrid.kf]

/-- An upstream input suffices for actual native delivery in the original
context. All resource-bearing books and marks are preserved. -/
theorem delivers (F : JField) : Executes step ingress (SeedTransfer.prepared (inlet F))
    (ScaleProfile.state 8 (SeedTransfer.prepared F)) := by
  have go : Executes step ingress (SeedTransfer.prepared (inlet F))
      (SeedTransfer.prepared (flight (inlet F))) :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  rw [flight_delivers] at go
  exact go

theorem upstream_empty_at_arrival_sites :
    let f := inlet (RemotePreparation.field true)
    f low high = zeroJ ∧ f high low = zeroJ ∧ f site site = zeroJ := by
  exact ⟨rfl,rfl,rfl⟩

/-- The incoming-only preparation is an actual deliverable physical class
from explicitly supplied upstream data. Admission of each original receiving
word is checked at the handoff. The joint bill charges all retained addresses. -/
theorem incoming_handoff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    let x := RemotePreparation.start true
    let handoff := ScaleProfile.state 8 x
    Executes step ingress (SeedTransfer.prepared (inlet (RemotePreparation.field true))) handoff ∧
    EndpointTarget.cls C handoff = EndpointTarget.cls C x ∧
    InClass C gTwo handoff SignRequirement.timed.val ∧
    ¬ InClass C gTwo handoff SignRequirement.bare.val ∧
    resource gTwo ⟨gTwo,ingress.append JointTicks.run⟩ = resource gTwo SignRequirement.bare.val ∧
    calibration gTwo (resource gTwo ⟨gTwo,ingress.append JointTicks.run⟩) = 3 := by
  dsimp only
  have eqBill : resource gTwo ⟨gTwo,ingress.append JointTicks.run⟩ = resource gTwo SignRequirement.timed.val := by
    change charge (ingress.append JointTicks.run) = charge JointTicks.run
    rw [charge_append,free,Finset.empty_union]
  have bill := eqBill.trans (EndpointTarget.same_original_account C hc hr).2.2.1.symm
  rw [ScaleProfile.profile C 8 (by decide)]
  exact ⟨delivers _, ScaleProfile.physical C 8 (by decide) _, (EndpointTarget.remote_only_named_target C hc hr).1.1,
    RemovalContract.bare_unavailable C true,bill,bill ▸ (EndpointTarget.same_original_account C hc hr).2.2.2⟩

private def endpoint {g h : Ctx} (w : Word Fr g h) : St g → St h :=
  match w with
  | .nil _ => id
  | .cons f rest => fun x => endpoint rest (act f x)

private theorem endpoint_of_run {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (ran : Executes step w x y) : endpoint w x = y := by
  induction w with
  | nil => exact ran
  | cons f rest ih =>
    obtain ⟨_,⟨_,rfl⟩,tail⟩ := ran
    exact ih tail

private theorem receiver_at (F : JField) :
    endpoint JointTicks.run (SeedTransfer.prepared F) =
      ServingMotion.finish (act (writer site) (SeedTransfer.prepared (JointTicks.lap F))) := rfl

set_option maxHeartbeats 3000000 in
private theorem receiver_scales (n : ℤ) (F : JField) :
    endpoint JointTicks.run (ScaleProfile.state n (SeedTransfer.prepared F)) =
      ScaleProfile.state n (endpoint JointTicks.run (SeedTransfer.prepared F)) := by
  change endpoint JointTicks.run (SeedTransfer.prepared (ScaleProfile.field n F)) = _
  rw [receiver_at,receiver_at]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change onlyAtJ site site (gainPair false (JointTicks.lap (ScaleProfile.field n F) site site)) =
    ScaleProfile.field n (onlyAtJ site site (gainPair false (JointTicks.lap F site site)))
  have first := fun (k : Fin 3) (X : JField) => (ScaleProfile.tick n k X).1
  have second := fun (k : Fin 3) (X : JField) => (ScaleProfile.tick n k X).2
  simp only [JointTicks.lap,TicksBeforePair.lap,first,second]
  rw [← ScaleProfile.localized,← ScaleProfile.project]
  rfl

/-- From a specified upstream input the whole transport and the unchanged
receiver reach the named physical finish, serving every original task at the
same three-address tariff. This implication takes the upstream data as input. -/
theorem end_to_end (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    let w := ingress.append JointTicks.run
    let x := SeedTransfer.prepared (inlet (RemotePreparation.field true))
    EndpointTarget.Hits C hr w x (fun q => q = EndpointTarget.cls C (ServingMotion.finish (occTwo site))) ∧
    resource gTwo ⟨gTwo,w⟩ = resource gTwo SignRequirement.bare.val ∧
    calibration gTwo (resource gTwo ⟨gTwo,w⟩) = 3 := by
  dsimp only
  obtain ⟨delivered,_,ad,_,bill,price⟩ := incoming_handoff C hc hr
  obtain ⟨z,served⟩ := ad.1
  obtain ⟨_,y,raw,all,goal⟩ := (EndpointTarget.remote_only_named_target C hc hr).1
  have scaled : z = ScaleProfile.state 8 y :=
    (endpoint_of_run _ served).symm.trans ((receiver_scales 8 _).trans
      (congrArg (ScaleProfile.state 8) (endpoint_of_run _ raw)))
  have same : EndpointTarget.cls C z = EndpointTarget.cls C y :=
    scaled ▸ ScaleProfile.physical C 8 (by decide) y
  have whole := (executes_append step ingress JointTicks.run _ _).mpr ⟨_,delivered,served⟩
  have priced : calibration gTwo (resource gTwo ⟨gTwo,ingress.append JointTicks.run⟩) ≤ _ :=
    bill ▸ (JointTicks.bare_serves_both C hc true).2.2.2
  exact ⟨⟨⟨⟨_,whole⟩,priced⟩,z,whole,fun q hq => same ▸ all q hq,same.trans goal⟩,bill,price⟩

#print axioms end_to_end

#print axioms flight_delivers
#print axioms upstream_empty_at_arrival_sites
#print axioms incoming_handoff
end APFOne.SourceHandoff
