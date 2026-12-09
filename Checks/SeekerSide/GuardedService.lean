import GeometricService
import MarkSelector

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)

namespace APFOne.GuardedService

/-- A setting, a mark test, a flight, and the original writer/keeper. Keeping
the test and the physical route separate also allows a rewiring check. -/
def history (actual test flown : Bool) : Word Fr gTwo gTwo :=
  (RouteSettings.setting actual).append ((MarkSelector.test test).append
    ((TwoRoutes.route flown).append (FirstPairRecord.fullProtocol site).val.2))

private theorem unique_end {g h : Ctx} (u : Word Fr g h) {x : St g} {v z : St h}
    (left : Executes step u x v) (right : Executes step u x z) : v = z := by
  induction u with
  | nil => exact left.symm.trans right
  | cons f u ih =>
    obtain ⟨_,⟨_,rfl⟩,left⟩ := left
    obtain ⟨_,⟨_,rfl⟩,right⟩ := right
    exact ih left right

theorem billed (actual test flown : Bool) :
    resource gTwo ⟨gTwo,history actual test flown⟩ = resource gTwo (pKeepTwo site).val := by
  change charge ((RouteSettings.setting actual).append ((MarkSelector.test test).append
    ((TwoRoutes.route flown).append (writeServe site)))) = _
  simp only [charge_append,RouteSettings.free,TwoRoutes.free,Finset.empty_union]
  have original : charge (writeServe site) = resource gTwo (pKeepTwo site).val := bill_at_every_phase 0 site
  rw [original]
  exact MarkSelector.paid test

/-- The installed read blocks the wrong test before the first flight tick.
On a passing test the exact raw setting is restored. There is no restriction
on which route someone has physically put after that test. -/
theorem runs_iff (F : JField) (actual test flown : Bool) (y : St gTwo) :
    Executes step (history actual test flown) (RouteService.start F) y ↔
    test = actual ∧ Executes step (FirstPairRecord.fullProtocol site).val.2
      (RouteService.arrival F flown actual) y := by
  let t := RouteService.tuned F actual
  have setState : Executes step (RouteSettings.setting actual) (RouteService.start F) t :=
    RouteSettings.run actual (RouteService.start F).1
  have flight : Executes step (TwoRoutes.route flown) t (RouteService.arrival F flown actual) :=
    TwoRoutes.run_from flown (LoadedResult.ctrl actual).2 F
  constructor
  · intro run
    obtain ⟨z,setRun,remaining⟩ := (executes_append step _ _ _ _).mp run
    obtain rfl : z = t := unique_end _ setRun setState
    obtain ⟨matchBit,tail⟩ := (MarkSelector.guard_suffix test actual _ _ y).mp remaining
    obtain ⟨v,travel,serve⟩ := (executes_append step _ _ _ _).mp tail
    exact ⟨matchBit,unique_end _ travel flight ▸ serve⟩
  · rintro ⟨matchBit,serve⟩
    apply (executes_append step _ _ _ _).mpr
    refine ⟨t,setState,(MarkSelector.guard_suffix test actual _ _ y).mpr ⟨matchBit,?_⟩⟩
    exact (executes_append step _ _ _ _).mpr ⟨_,flight,serve⟩

/-- Admission, including the full three-address resource, is precisely the
value of the physical guard for every route wired to its output. -/
theorem admitted_iff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (actual test flown : Bool) :
    InClass C gTwo (RouteService.start GeometricService.source) ⟨gTwo,history actual test flown⟩ ↔
      test = actual := by
  constructor
  · rintro ⟨⟨y,go⟩,_⟩
    exact ((runs_iff _ _ _ _ _).mp go).1
  · intro eq
    obtain ⟨_,_,_,_,_,server,_,_,_,_,_,_,_,_⟩ :=
      RouteService.full_service C hc hr _ GeometricService.reaches_original_joints flown actual
    exact ⟨⟨_,(runs_iff _ _ _ _ _).mpr ⟨eq,server⟩⟩,
      billed actual test flown ▸ (ServingMotion.admitted_from_start C hc site Finset.univ).2⟩

theorem exactly_one_admitted (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (wiring : Bool → Bool) (actual : Bool) :
    ∃! t, InClass C gTwo (RouteService.start GeometricService.source) ⟨gTwo,history actual t (wiring t)⟩ :=
  ⟨actual,(admitted_iff C hc hr _ _ _).mpr rfl,fun t go => (admitted_iff C hc hr actual t (wiring t)).mp go⟩

/-- The guarded history preserves the literal first grid writer at the
same incident state, the actual recorded key, finish class and full task. -/
theorem service (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (actual flown : Bool) :
    let server := FirstPairRecord.fullProtocol site
    let arrival := RouteService.arrival GeometricService.source flown actual
    let cut := RouteService.cut flown actual
    let y := ServingMotion.finish cut
    let whole := history actual actual flown
    server.val.2 = Word.cons (writer site) (pKeepTwo site).val.2 ∧
    (∀ r, arrival.1.1 r = false) ∧ step gTwo gTwo (writer site) arrival cut ∧
    cut.1.1 (pairKey site) = true ∧
    APFB01.physicalClass (InClass C gTwo) y =
      APFB01.physicalClass (InClass C gTwo) (ServingMotion.finish (LoadedResult.target actual)) ∧
    Executes step server.val.2 arrival y ∧ InClass C gTwo arrival server.val ∧
    server ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    (∀ task ∈ (alignTwo C hr site).carried, task.val (APFB01.physicalClass (InClass C gTwo) y) = true) ∧
    Executes step whole (RouteService.start GeometricService.source) y ∧
    InClass C gTwo (RouteService.start GeometricService.source) ⟨gTwo,whole⟩ ∧
    resource gTwo ⟨gTwo,whole⟩ = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,whole⟩) = 3 := by
  dsimp only
  obtain ⟨word,write,key,_,cls,exec,admit,task,_,member,_,_,_,_⟩ :=
    RouteService.full_service C hc hr _ GeometricService.reaches_original_joints flown actual
  have bill := billed actual actual flown
  exact ⟨word,fun _ => rfl,write,key,cls,exec,admit,member,task,(runs_iff _ _ _ _ _).mpr ⟨rfl,exec⟩,
    (admitted_iff C hc hr _ _ _).mpr rfl,bill,bill ▸ ServingMotion.exact_bill site⟩

/-- Among every possible wiring of these two physical guard branches, the
observable score matches the actual setting on every admitted trial exactly
when each guard is attached to its corresponding three-tick route. -/
theorem faithful_wiring_iff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (wiring : Bool → Bool) :
    (∀ a t, InClass C gTwo (RouteService.start GeometricService.source) ⟨gTwo,history a t (wiring t)⟩ →
      IndependentInlet.fraction ((RouteService.arrival GeometricService.source (wiring t) a).1.2 site site) =
        NativePreparation.equalSum (NativePreparation.original (RouteService.arrival GeometricService.source (wiring t) a))) ↔
    wiring = id := by
  constructor
  · intro h
    funext a
    exact (RouteService.scores_agree_iff _ GeometricService.reaches_original_joints _ _).mp
      (h a a ((admitted_iff C hc hr _ _ _).mpr rfl))
  · rintro rfl a t accepted
    exact (RouteService.scores_agree_iff _ GeometricService.reaches_original_joints _ _).mpr
      ((admitted_iff C hc hr _ _ _).mp accepted)

/-- A source-side characterization that uses only the names of the actual
flight words: both paths are used and the reference setting takes the
already named second-way ingress. No weight or outcome is assumed. -/
def coversRoutes (wiring : Bool → Bool) : Prop :=
  ∀ r, ∃ a, TwoRoutes.route (wiring a) = TwoRoutes.route r

def referenceFlight (wiring : Bool → Bool) : Prop :=
  TwoRoutes.route (wiring false) = SourceHandoff.ingress

private theorem route_injective : Function.Injective TwoRoutes.route := by
  intro x y eq
  cases x <;> cases y <;> first | rfl | cases eq

theorem wiring_iff_two_flights_and_reference (wiring : Bool → Bool) :
    wiring = id ↔ coversRoutes wiring ∧ referenceFlight wiring := by
  constructor
  · rintro rfl
    exact ⟨fun r => ⟨r,rfl⟩,rfl⟩
  · rintro ⟨covers,ref⟩
    have base : wiring false = false := route_injective ref
    obtain ⟨a,ran⟩ := covers true
    have turned : wiring a = true := route_injective ran
    cases a
    · rw [base] at turned
      cases turned
    · funext b
      cases b <;> assumption

/-- Each physical condition is independent. The reversed switch uses both
routes; the fixed reference switch executes the default reference flight.
Both receive full B06 service by the same generic service theorem. -/
theorem independent_source_conditions :
    (coversRoutes (fun b => !b) ∧ ¬ referenceFlight (fun b => !b)) ∧
    (referenceFlight (fun _ => false) ∧ ¬ coversRoutes (fun _ => false)) := by
  constructor
  · refine ⟨fun r => ⟨!r,by cases r <;> rfl⟩,?_⟩
    intro h
    have e : true = false := route_injective h
    cases e
  · refine ⟨rfl,?_⟩
    intro h
    obtain ⟨_,eq⟩ := h true
    have e : false = true := route_injective eq
    cases e

end APFOne.GuardedService
#print axioms APFOne.GuardedService.runs_iff
#print axioms APFOne.GuardedService.exactly_one_admitted
#print axioms APFOne.GuardedService.service
#print axioms APFOne.GuardedService.faithful_wiring_iff
#print axioms APFOne.GuardedService.wiring_iff_two_flights_and_reference
#print axioms APFOne.GuardedService.independent_source_conditions
