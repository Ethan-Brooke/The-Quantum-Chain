import JointRestoration
import ResponseDependence
import RhythmAlignment
import ProtocolPhase
import PhaseResponse

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.RemoteRepair APFOne.ReturnedSinglet APFOne.OccupiedRhythm
open APFOne.KnockProfile APFOne.JointRestoration

namespace APFOne.PhaseRepair

private def advanceBoth (x : St gTwo) := withField x (lap x.1.2)

private theorem run_advance (x : St gTwo) : Executes step lapWord x (advanceBoth x) := by
  exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
    _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

private theorem turn_tick (k : Fin 3) (F : JField) :
    turnField (tickFirst k F) = tickFirst k (turnField F) ∧
    turnField (tickSecond k F) = tickSecond k (turnField F) := by
  constructor <;> funext p q <;> apply Prod.ext <;> apply Num4.ext <;>
    simp [turnField,turnJ,turnInPlace,uTurn,qmul,tickFirst,tickSecond,
      swapJ,MarkGrid.tickField,MarkWorld.relay] <;> ring

private theorem turn_lap (F : JField) : turnField (lap F) = lap (turnField F) := by
  have h (k : Fin 3) (f : JField) : turnField (advance k f) = advance k (turnField f) := by
    unfold advance
    rw [(turn_tick k _).2,(turn_tick k _).1]
  unfold lap
  rw [h,h,h]

private theorem lap_phase (n : Nat) (x : St gTwo) :
    advanceBoth (orbit n x) = orbit n (advanceBoth x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change advanceBoth (orbit n (act knock x)) = orbit n (act knock (advanceBoth x))
    rw [ih]
    exact congrArg (orbit n) (Prod.ext (Prod.ext rfl (turn_lap x.1.2).symm) rfl)

private theorem scale_phase (n : Nat) (x : St gTwo) :
    orbit n (restored x) = restored (orbit n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change orbit n (act knock (restored x)) = restored (orbit n (act knock x))
    rw [← ih]
    exact congrArg (orbit n) (Prod.ext (Prod.ext rfl (ScaleProfile.turn (-16) x.1.2)) rfl)

private theorem unique_end {g h : Ctx} (w : Word Fr g h) (x : St g) (y z : St h)
    (a : Executes step w x y) (b : Executes step w x z) : y = z := by
  induction w with
  | nil => exact a.symm.trans b
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,a⟩ := a
    obtain ⟨_,⟨_,rfl⟩,b⟩ := b
    exact ih _ _ _ a b

private theorem phase_probe (C : NNReal) (hc : 1 ≤ C) (n : Nat) (x : St gTwo) :
    InClass C gTwo (orbit n x) (probe home) ↔ InClass C gTwo x (probe home) :=
  (probe_iff C hc home _).trans ((guard_at_every_phase n home x).trans (probe_iff C hc home x).symm)

/-- Choose any knock phase, apply the identical disturbance and the identical
repair there, and run the entire original server. Only the three original
records are billed. The probe fails at the damaged cut and returns at recovery. -/
theorem same_response_at_every_phase (C : NNReal) (hc : 1 ≤ C) (x : St gTwo)
    (f : x.1.2 = seed) (paid : x.1.1 (pairKey home) = true) (n : Nat) :
    let a := orbit n x
    let d := orbit n (disrupted x)
    let y := orbit n (restored x)
    Executes step lapWord a d ∧ Executes step repair d y ∧
    InClass C gTwo a (probe home) ∧ ¬ InClass C gTwo d (probe home) ∧
    InClass C gTwo y (probe home) ∧
    APFB01.physicalClass (InClass C gTwo) y = APFB01.physicalClass (InClass C gTwo) a ∧
    Executes step (pKeepTwo home).val.2 y (ServingMotion.finish y) ∧
    InClass C gTwo a ⟨gTwo,experiment⟩ ∧
    resource gTwo ⟨gTwo,experiment⟩ = resource gTwo (pKeepTwo home).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,experiment⟩) = 3 := by
  dsimp only
  obtain ⟨first,second,serve,admitted,bill,three⟩ := original_response C hc x f paid
  obtain ⟨live,missing,_,_,again,_⟩ := loss_and_return C hc x f paid
  have atD := unique_end lapWord x _ _ (run_advance x) first
  obtain ⟨mid,go,_,⟨ready,rfl⟩,eq⟩ := (executes_append step _ _ _ _).mp second
  obtain rfl := unique_end lapWord (disrupted x) _ _ (run_advance _) go
  have firstN : Executes step lapWord (orbit n x) (orbit n (disrupted x)) := by
    rw [← atD,← lap_phase]
    exact run_advance _
  have extra := run_advance (orbit n (disrupted x))
  rw [lap_phase] at extra
  have secondN : Executes step repair (orbit n (disrupted x)) (orbit n (restored x)) := by
    refine (executes_append step _ _ _ _).mpr ⟨_,extra,_,⟨(guard_at_every_phase n home _).mpr ready,rfl⟩,?_⟩
    exact (commutes_at_every_phase n home _).trans (congrArg (orbit n) eq)
  have same : APFB01.physicalClass (InClass C gTwo) (orbit n (restored x)) =
      APFB01.physicalClass (InClass C gTwo) (orbit n x) := by
    rw [scale_phase]
    exact ScaleProfile.physical C (-16) (by decide) _
  have suff := (every_phase_serves_original C hc home (restored x) paid n).2.1
  have suffix := (execution_after_knocks n _ _ _).mp suff
  have all := (executes_append step _ _ _ _).mpr ⟨_,firstN,(executes_append step _ _ _ _).mpr ⟨_,secondN,suffix⟩⟩
  exact ⟨firstN,secondN,(phase_probe C hc n x).mpr live,fun h => missing ((phase_probe C hc n _).mp h),
    (phase_probe C hc n _).mpr again,same,suffix,⟨⟨_,all⟩,admitted.2⟩,bill,three⟩

#print axioms same_response_at_every_phase

/-- The very same member pair relation is physically disrupted and restored at
every knock phase. Both individual sides are possible before and after. -/
theorem member_relation_before_during_after (x : St gTwo) (f : x.1.2 = seed)
    (n : Nat) (s t : Bool) :
    (outcomes home (orbit n x) s t ↔ t = !s) ∧
      ¬ outcomes home (orbit n (disrupted x)) s t ∧
      (outcomes home (orbit n (restored x)) s t ↔ t = !s) := by
  rw [same_outcomes_at_every_phase,same_outcomes_at_every_phase,same_outcomes_at_every_phase]
  refine ⟨?_,?_,?_⟩
  · change TiedGrid.canBe (x.1.2 home home) (s,t) ↔ _
    rw [f]
    exact named_outcomes home s t
  · change ¬ TiedGrid.canBe (lap seed home home) (s,t)
    rw [show lap seed home home = zeroJ from rfl]
    cases s <;> cases t <;> simp [TiedGrid.canBe,TwoWays.firstOpen,zeroJ]
  · change TiedGrid.canBe (ScaleProfile.joint (-16) (x.1.2 home home)) (s,t) ↔ _
    rw [f]
    change TiedGrid.canBe homeJoint (s,t) ↔ _
    cases s <;> cases t <;> simp [TiedGrid.canBe,TwoWays.firstOpen,TwoWays.secondOpen,TwoWays.gainFirst,MarkWorld.SideOpen,homeJoint]

private theorem same_prefix_bill (n : Nat) (w v : Word Fr gTwo gTwo)
    (e : OccupiedFlight.charge w = OccupiedFlight.charge v) :
    OccupiedFlight.charge (afterKnocks n w) = OccupiedFlight.charge (afterKnocks n v) := by
  induction n with
  | zero => exact e
  | succ n ih => exact congrArg (fun tail => keptFrag gTwo gTwo gTwo knock ∪ tail) ih

/-- Admission and exact record equality include the word reaching the selected
phase, the perturbation, repair and the unmodified complete serving word. -/
theorem whole_experiment_from_start (C : NNReal) (hc : 1 ≤ C) (x : St gTwo)
    (f : x.1.2 = seed) (paid : x.1.1 (pairKey home) = true) (n : Nat) :
    let w := afterKnocks n experiment
    InClass C gTwo x ⟨gTwo,w⟩ ∧
    resource gTwo ⟨gTwo,w⟩ = resource gTwo (pKeepTwo home).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,w⟩) = 3 := by
  obtain ⟨_,_,_,_,_,_,_,admitted,bill,_⟩ := same_response_at_every_phase C hc x f paid n
  have orig := every_phase_serves_original C hc home x paid n
  have eq := same_prefix_bill n experiment ((pKeepTwo home).val.2 : Word Fr gTwo gTwo) bill
  have full : resource gTwo ⟨gTwo,afterKnocks n experiment⟩ = resource gTwo (pKeepTwo home).val := eq.trans orig.2.2.1
  obtain ⟨⟨out,h⟩,_⟩ := admitted
  exact ⟨⟨⟨out,(execution_after_knocks n experiment x out).mpr h⟩,
    full ▸ (ServingMotion.admitted_from_start C hc home Finset.univ).2⟩,
    full,(congrArg (calibration gTwo) full).trans (ServingMotion.exact_bill home)⟩

#print axioms member_relation_before_during_after
#print axioms whole_experiment_from_start


/-- Both original comparison alignments support the same all-phase repair of
their full joint, including the exact paid service, despite their distinct periods. -/
theorem restoration_does_not_select_four (C : NNReal) (hc : 1 ≤ C) :
    let x := fun b => compareStart (occTwo home) b
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let a := fun b => OccupiedRestoration.ringAlignment C hr home b
    carrier C (x false) 1 ≠ carrier C (x false) 0 ∧
    carrier C (x false) 2 = carrier C (x false) 0 ∧
    carrier C (x true) 2 ≠ carrier C (x true) 0 ∧
    carrier C (x true) 4 = carrier C (x true) 0 ∧
    ∀ b : Bool, Retarget.Proposed C hr {⟨gTwo,a b⟩} ∧
      (a b).carried = (alignTwo C hr home).carried ∧
      pKeepTwo home ∈ Retarget.joints C hr gTwo (a b).carried ∧
      ∀ n : Nat,
        (∀ s t : Bool, (outcomes home (orbit n (x b)) s t ↔ t = !s) ∧
          ¬ outcomes home (orbit n (disrupted (x b))) s t ∧
          (outcomes home (orbit n (restored (x b))) s t ↔ t = !s)) ∧
        APFB01.physicalClass (InClass C gTwo) (orbit n (restored (x b))) = carrier C (x b) n ∧
        InClass C gTwo (x b) ⟨gTwo,afterKnocks n experiment⟩ ∧
        resource gTwo ⟨gTwo,afterKnocks n experiment⟩ = resource gTwo (pKeepTwo home).val ∧
        calibration gTwo (resource gTwo ⟨gTwo,afterKnocks n experiment⟩) = 3 := by
  dsimp only
  have paid := ((ServingMotion.executes_iff home _ _).mp (ServingMotion.named_occupant_sides home).1).1
  obtain ⟨_,one,two,half,four,_⟩ := same_task_different_periods C hc home (occTwo home) paid
  refine ⟨one,two,half,four,?_⟩
  intro b
  have occ := OccupiedRestoration.rhythm_control_as_occupied C hc home b
  refine ⟨occ.1,occ.2.2.1,occ.2.2.2.2.2.1,?_⟩
  intro n
  let x := compareStart (occTwo home) b
  have grid : x.1.2 = seed := rfl
  have restore := same_response_at_every_phase C hc x grid paid n
  exact ⟨member_relation_before_during_after x grid n,restore.2.2.2.2.2.1,
    whole_experiment_from_start C hc x grid paid n⟩

#print axioms restoration_does_not_select_four


/-- The concrete phase-sensitive experiment is an affordable continuation,
and it lies outside the supplied serving protocol type. -/
theorem phase_probe_outside_protocols :
    (⟨gTwo,PhaseResponse.probeWord⟩ : WordFrom Fr gTwo) ∉ protocols gTwo := by
  intro member
  let pr : Pr gTwo := ⟨⟨gTwo,PhaseResponse.probeWord⟩,member⟩
  let x := compareStart (occTwo home) true
  have paid := ((ServingMotion.executes_iff home _ _).mp (ServingMotion.named_occupant_sides home).1).1
  obtain ⟨_,_,_,different,back,_⟩ := same_task_different_periods (1 : NNReal) le_rfl home (occTwo home) paid
  have half : carrier 1 x 4 ≠ carrier 1 x 2 := fun e => different (e.symm.trans back)
  have distinguishes := (PhaseResponse.fixed_probe_detects_half_return 1 x).mpr half
  exact distinguishes ((OriginalProtocolPhase.protocol_available_at_every_knock 1 pr x 2).trans
    (OriginalProtocolPhase.protocol_available_at_every_knock 1 pr x 4).symm)

#print axioms phase_probe_outside_protocols

end APFOne.PhaseRepair
