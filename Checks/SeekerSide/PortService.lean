import GuardedService
import PortSelector

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)

namespace APFOne.PortService

/-- Both branches expose the hidden bit on the same two ports with the
same wire. A positive native read at the selected port precedes its flight. -/
def history (actual port flown : Bool) : Word Fr gTwo gTwo :=
  (RouteSettings.setting actual).append ((PortSelector.test port).append
    ((TwoRoutes.route flown).append (FirstPairRecord.fullProtocol site).val.2))

private theorem after_setting {h : Ctx} (F : JField) (actual : Bool) (tail : Word Fr gTwo h) (y : St h) :
    Executes step ((RouteSettings.setting actual).append tail) (RouteService.start F) y ↔
    Executes step tail (RouteService.tuned F actual) y := by
  constructor
  · intro go
    obtain ⟨v,setting,rest⟩ := (executes_append step _ _ _ _).mp go
    obtain ⟨_,⟨_,rfl⟩,rfl⟩ := setting
    have equal : RouteService.tuned F actual = act (RouteSettings.gate actual) (RouteService.start F) :=
      (RouteSettings.fire actual (RouteService.start F).1).2
    rw [equal]
    exact rest
  · intro go
    exact (executes_append step _ _ _ _).mpr ⟨_,RouteSettings.run actual (RouteService.start F).1,go⟩

theorem same_endpoints (F : JField) (a p r : Bool) (y : St gTwo) :
    Executes step (history a p r) (RouteService.start F) y ↔
    Executes step (GuardedService.history a p r) (RouteService.start F) y := by
  unfold history GuardedService.history
  rw [after_setting,after_setting]
  exact (PortSelector.guard_suffix p a _ _ y).trans (MarkSelector.guard_suffix p a _ _ y).symm

theorem billed (actual port flown : Bool) :
    resource gTwo ⟨gTwo,history actual port flown⟩ = resource gTwo (pKeepTwo site).val := by
  change charge ((RouteSettings.setting actual).append ((PortSelector.test port).append
    ((TwoRoutes.route flown).append (writeServe site)))) = _
  simp only [charge_append,RouteSettings.free,TwoRoutes.free,Finset.empty_union]
  have original : charge (writeServe site) = resource gTwo (pKeepTwo site).val := bill_at_every_phase 0 site
  rw [original]
  exact PortSelector.paid port

theorem admitted_iff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (a p r : Bool) :
    InClass C gTwo (RouteService.start GeometricService.source) ⟨gTwo,history a p r⟩ ↔ p = a := by
  constructor
  · rintro ⟨⟨y,go⟩,_⟩
    exact ((GuardedService.runs_iff _ _ _ _ _).mp ((same_endpoints _ _ _ _ _).mp go)).1
  · intro eq
    obtain ⟨⟨y,go⟩,_⟩ := (GuardedService.admitted_iff C hc hr a p r).mpr eq
    exact ⟨⟨y,(same_endpoints _ _ _ _ _).mpr go⟩,billed a p r ▸
      (ServingMotion.admitted_from_start C hc site Finset.univ).2⟩

/-- For a given physical wiring of the two branches, admitting either port
gives exactly one flight. This is a family of ordinary native words. -/
theorem available_flight (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (wiring : Bool → Bool) (a r : Bool) :
    (∃ p, InClass C gTwo (RouteService.start GeometricService.source) ⟨gTwo,history a p (wiring p)⟩ ∧
      wiring p = r) ↔ wiring a = r := by
  constructor
  · rintro ⟨p,paid,eq⟩
    obtain rfl := (admitted_iff C hc hr _ _ _).mp paid
    exact eq
  · intro eq
    exact ⟨a,(admitted_iff C hc hr _ _ _).mpr rfl,eq⟩

theorem full_service (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (a r : Bool) :
    let server := FirstPairRecord.fullProtocol site
    let start := RouteService.start GeometricService.source
    let arrival := RouteService.arrival GeometricService.source r a
    let cut := RouteService.cut r a
    let finish := ServingMotion.finish cut
    let whole := history a a r
    (∀ key, arrival.1.1 key = false) ∧
    server.val.2 = Word.cons (writer site) (pKeepTwo site).val.2 ∧
    step gTwo gTwo (writer site) arrival cut ∧ cut.1.1 (pairKey site) = true ∧
    APFB01.physicalClass (InClass C gTwo) finish =
      APFB01.physicalClass (InClass C gTwo) (ServingMotion.finish (LoadedResult.target a)) ∧
    Executes step server.val.2 arrival finish ∧ InClass C gTwo arrival server.val ∧
    server ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    (∀ task ∈ (alignTwo C hr site).carried, task.val (APFB01.physicalClass (InClass C gTwo) finish) = true) ∧
    Executes step whole start finish ∧ InClass C gTwo start ⟨gTwo,whole⟩ ∧
    resource gTwo ⟨gTwo,whole⟩ = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,whole⟩) = 3 := by
  dsimp only
  obtain ⟨w,empty,write,key,cls,exec,paid,mem,task,whole,_,_,_⟩ := GuardedService.service C hc hr a r
  have bill := billed a a r
  exact ⟨empty,w,write,key,cls,exec,paid,mem,task,(same_endpoints _ _ _ _ _).mpr whole,
    (admitted_iff C hc hr a a r).mpr rfl,bill,bill ▸ ServingMotion.exact_bill site⟩

/-- The two physically testable facts about the source are sufficient and
necessary in this two-route assembly. Neither asks the writer for a score. -/
theorem faithful_iff_source_flights (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (wiring : Bool → Bool) :
    (∀ a p, InClass C gTwo (RouteService.start GeometricService.source) ⟨gTwo,history a p (wiring p)⟩ →
      IndependentInlet.fraction ((RouteService.arrival GeometricService.source (wiring p) a).1.2 site site) =
        NativePreparation.equalSum (NativePreparation.original (RouteService.arrival GeometricService.source (wiring p) a))) ↔
    GuardedService.coversRoutes wiring ∧ GuardedService.referenceFlight wiring := by
  rw [← GuardedService.wiring_iff_two_flights_and_reference]
  constructor
  · intro h
    funext a
    exact (RouteService.scores_agree_iff _ GeometricService.reaches_original_joints _ _).mp
      (h a a ((admitted_iff C hc hr a a (wiring a)).mpr rfl))
  · rintro rfl a p h
    exact (RouteService.scores_agree_iff _ GeometricService.reaches_original_joints _ _).mpr
      ((admitted_iff C hc hr _ _ _).mp h)

end APFOne.PortService
#print axioms APFOne.PortService.same_endpoints
#print axioms APFOne.PortService.available_flight
#print axioms APFOne.PortService.full_service
#print axioms APFOne.PortService.faithful_iff_source_flights
