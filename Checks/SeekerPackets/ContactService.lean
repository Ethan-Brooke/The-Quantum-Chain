import ContactGate
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp emit landed transport analysed_by_flight)
open Seeker.RingTest Seeker.Core Seeker.Settled
namespace Seeker.Contact

def cut (m : Memory) (x y : D) :=
  CornerScalar.state (send x + send y) (FirstPairRecord.target site m)

theorem delivers (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (x y : D) (ok : evenPair x y) :
    let arrived := atGate m x y
    let done := ServingMotion.finish (cut m x y)
    let w := LoadedInlet.preparedServer
    WriterBoundary.ServesAt C hr arrived (cut m x y) ∧
    (cut m x y).1.1 (pairKey site) = true ∧ (cut m x y).2 = m ∧
    Executes step w.val.2 (start m x y) done ∧ InClass C gTwo (start m x y) w.val ∧
    APFB01.physicalClass (InClass C gTwo) done =
      APFB01.physicalClass (InClass C gTwo) (ServingMotion.finish (FirstPairRecord.target site m)) ∧
    (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo) done) = true) ∧
    (∀ d : Dist gTwo, supportOf gTwo w d = supportOf gTwo (pKeepTwo site) d) ∧
    w ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    resource gTwo w.val = resource gTwo (pKeepTwo site).val ∧ calibration gTwo (resource gTwo w.val) = 3 := by
  dsimp only
  obtain ⟨_,same,write,paid,rest,_,target,joint,go,adm,all,supp,bill,price⟩ :=
    ScaledService.service_from_scaled_filter C hc hr site (LoadedInlet.fly (source x y))
      (send x + send y) ((localWorks x y).mpr ok) (projected (send x) (send y)) m
  have exec : Executes step LoadedInlet.preparedServer.val.2 (start m x y)
      (ServingMotion.finish (cut m x y)) :=
    (executes_append step SourceHandoff.ingress (writeServe site) _ _).mpr
      ⟨_,(flight m x y).2.2.1,go⟩
  obtain ⟨s,j⟩ := LoadedInlet.full_joint C hr
  refine ⟨⟨same,write,go,adm,joint,all,supp,bill,price⟩,paid,rest,exec,
    ⟨⟨_,exec⟩,?_⟩,target,all,s,j,LoadedInlet.bill,?_⟩
  · rw [LoadedInlet.bill]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · rw [LoadedInlet.bill]
    exact ServingMotion.exact_bill site

theorem allTrials (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (x y : D) :
    InClass C gTwo (start m x y) LoadedInlet.preparedServer.val ↔ evenPair x y := by
  constructor
  · rintro ⟨⟨z,go⟩,_⟩
    change Executes step (SourceHandoff.ingress.append (writeServe site)) _ _ at go
    obtain ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,h,_⟩ := go
    exact (firstGate m x y).mp h.1
  · intro h
    exact (delivers C hc hr m x y h).2.2.2.2.1

theorem onRings (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (z w : APFPaper5.K1.SideAndRing.St)
    (hz : APFPaper5.K1.SideAndRing.held z) (hw : APFPaper5.K1.SideAndRing.held w) :
    InClass C gTwo (start m (readD z) (readD w)) LoadedInlet.preparedServer.val ↔ z.1 = w.1 :=
  (allTrials C hc hr m _ _).trans (sidePhase z w hz hw).symm

theorem rawGain (x y : D) (h : evenPair x y) :
    send x + send y = if pole x then (0,2) else (0,-2) := by
  unfold send
  rw [← (sideIff x y).mpr h]
  cases pole x <;> decide

theorem namedBranch (j : Bool) (x y : D) (h : evenPair x y) (hp : pole x = true) :
    ServingMotion.finish (cut (LoadedResult.ctrl j).2 x y) =
      ServingMotion.finish (RouteService.cut true j) := by
  unfold cut
  rw [rawGain x y h,hp]
  rfl

end Seeker.Contact
